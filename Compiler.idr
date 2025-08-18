module CompilerBackend

import Data.String
import Data.SnocList

--- HELPERS
lookup : Eq a => a -> SnocList (a, b) -> Maybe b
lookup x [<] = Nothing
lookup x (sx :< y) = Just (snd y)

fromRights : List (Either a b) -> Either a (List b)
fromRights [] = Right []
fromRights ((Left e) :: xs) = Left e
fromRights ((Right x) :: xs) = Right (x :: !(fromRights xs))

--- SYNTAX
VarName : Type
VarName = String

data Backend
  = Scheme
  | JS

data Ty
  = TInt
  | TBool
  | TChar
  | Fn (List Ty) Ty

Eq Ty where
  TInt  == TInt  = True
  TBool == TBool = True
  (Fn as r) == (Fn bs s) = assert_total $ (as == bs) && (r == s)  -- ??
  _ == _ = False

data Expr
  = Var VarName
  | Lam (List (VarName, Ty)) Expr
  | App Expr (List Expr)
  | BackendFn (List (Backend, String)) Ty (List Expr)
  | ILit Int
  | ZeroEq Expr
  | BLit Bool
  | ITE Expr Expr Expr

--- TYPECHECKING
TCContext : Type
TCContext = SnocList (VarName, Ty)

data TCError
  = AppedNonFunction Ty
  | FnArgMismatch Ty Ty
  | ITECondNotBool Ty
  | ITEBranchMismatch Ty Ty
  | ZeroEqTyMismatch Ty
  | OutOfScope VarName

anyDiff : Eq a => List a -> List a -> Maybe (a, a)
anyDiff [] ys = Nothing
anyDiff (x :: xs) [] = Nothing
anyDiff (x :: xs) (y :: ys) = if x /= y then Just (x, y) else anyDiff xs ys

synth : TCContext -> Expr -> Either TCError Ty
synth gamma (Var x) = case lookup x gamma of
  Nothing => Left $ OutOfScope x
  Just ty => Right ty
synth gamma (Lam args body) = Right (Fn (map snd args) !(synth (gamma ++ cast args) body))
synth gamma (App f xs) = case (synth gamma f, map (synth gamma) xs) of
  (Right (Fn argTys rTy), xTys) => case fromRights xTys of
    Left  e   => Left e
    Right tys => case anyDiff argTys tys of
      Nothing => Right rTy
      Just (x, y)  => Left $ FnArgMismatch x y
  (Right ty, xtys) => Left $ AppedNonFunction ty
  (e, _) => e
synth gamma (BackendFn _ r es) = case fromRights (map (synth gamma) es) of
  Left  e => Left e
  Right _ => Right r
synth gamma (ILit i) = Right TInt
synth gamma (ZeroEq e) = case synth gamma e of
  Right TInt => Right TBool
  Right ty => Left $ ZeroEqTyMismatch ty
  e => e
synth gamma (BLit x) = Right TBool
synth gamma (ITE c t e) = case (synth gamma c, synth gamma t, synth gamma e) of
  (Left e, _, _) => Left e
  (Right TBool, Left e, z) => Left e
  (Right TBool, Right t, Left e) => Left e
  (Right TBool, Right t, Right e) => if t == e then Right t else Left $ ITEBranchMismatch t e
  (Right ty, y, z) => Left $ ITECondNotBool ty

--- COMPILATION
data CompileError
  = NoBackendFnSpecified Backend Ty (List Expr)
  | TypeError TCError

compile : Backend -> Expr -> Either CompileError String
compile Scheme (Var x) = Right x
compile Scheme (Lam args body) = Right "(lambda (\{unwords $ map fst args}) \{!(compile Scheme body)})"
compile Scheme (App f xs) =
  let f = !(compile Scheme f)
      xs = !(fromRights (map (compile Scheme) xs))
  in Right "(\{f} \{unwords xs})"
compile Scheme (BackendFn [] r es) = Left (NoBackendFnSpecified Scheme r es)
compile Scheme (BackendFn ((Scheme, f) :: _) _ es) = compile Scheme (App (Var f) es)
compile Scheme (BackendFn (_ :: fns) r es) = compile Scheme (BackendFn fns r es)
compile Scheme (ILit i) = Right $ show i
compile Scheme (ZeroEq e) = Right "(eq? 0 \{!(compile Scheme e)})"
compile Scheme (BLit False) = Right "#f"
compile Scheme (BLit True) = Right "#t"
compile Scheme (ITE c t e) =
  let c = !(compile Scheme c)
      t = !(compile Scheme t)
      e = !(compile Scheme e)
  in Right "(if \{c} \{t} \{e})"

compile JS (Var x) = Right x
compile JS (Lam args body) = Right "((\{joinBy ", " $ map fst args}) => \{!(compile JS body)})"
compile JS (App f xs) =
  let f = !(compile JS f)
      xs = !(fromRights (map (compile JS) xs))
  in Right "\{f}(\{joinBy ", " xs})"
compile JS (BackendFn [] r es) = Left (NoBackendFnSpecified JS r es)
compile JS (BackendFn ((JS, f) :: _) _ es) = compile JS (App (Var f) es)
compile JS (BackendFn (_ :: fns) r es) = compile JS (BackendFn fns r es)
compile JS (ILit i) = Right $ show i
compile JS (ZeroEq e) = Right "\{!(compile JS e)} == 0"
compile JS (BLit False) = Right "false"
compile JS (BLit True) = Right "true"
compile JS (ITE c t e) =
  let c = !(compile JS c)
      t = !(compile JS t)
      e = !(compile JS e)
  in Right "\{c} ? \{t} : \{e}"

run : Backend -> Expr -> Either CompileError String
run b e = case synth [<] e of
  Left  e => Left $ TypeError e
  Right _ => compile b e

--- EXAMPLES
add : Expr -> Expr -> Expr
add x y = BackendFn
          [ (Scheme, "+")
          , (JS,     "((x, y) => x + y)")
          ] TInt [x, y]

ex1 : Expr
ex1 = add (ILit 3) (ILit 4)
-- Scheme: (+ 3 4)
-- JS: ((x, y) => x + y)(3, 4)

ex2 : Expr
ex2 = ITE (ZeroEq (add (ILit (-2)) (ILit 2)))
          (ILit 42)
          (ILit 0)
-- Scheme: (if (eq? 0 (+ -2 2)) 42 0)
-- JS: ((x, y) => x + y)(-2, 2) == 0 ? 42 : 0
