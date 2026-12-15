import CadenasK
import FuentesK

/-!
# Elaborador de cadenas de resolución

Cada fuente produce una aplicación de «origen». Cada resolución produce
una aplicación de «paso». Una cadena da un teorema de tipo Sigue s c,
con s el banco fijo y c el numeral de la cláusula deducida. El núcleo
comprueba el tipo de cada término y las reducciones de naturales.
-/
open Lean Elab Command
namespace Particion592.Nucleo.Generar

def literalMascara : Entrada Nat := do
  let n ← breve
  let mut z := 0
  for _ in [:n] do z := z ||| (1 <<< (← breve))
  return z

def banco : Entrada Expr := do
  let n ← breve
  let mut l := #[]
  for _ in [:n] do l := l.push (mkRawNatLit (← literalMascara))
  return arbol (mkConst ``Nat) l 0 n

elab "tomaBanco% " path:str : term => leer path.getString banco

structure Paso where
  valor : Expr
  demo : Expr
  deriving Inhabited

def eslabon (s : Expr) (a b : Paso) (i : Nat) : Paso :=
  let j := mkRawNatLit i
  ⟨mkApp3 (mkConst ``resolver) j a.valor b.valor,
    mkApp6 (mkConst ``paso) s j a.valor b.valor a.demo b.demo⟩

def justificacion (s : Expr) (p : Array Paso) : Entrada (Nat × Expr) := do
  let c ← literalMascara
  let t ← breve
  if t=0 then return (c,mkApp2 (mkConst ``origen) s (← pqt))
  let mut a := p[← breve]!
  for _ in [:t-1] do
    let b := p[← breve]!
    let l ← breve
    a := if l%2=0 then eslabon s b a (l/2) else eslabon s a b (l/2)
  return (c,a.demo)

def emitir (s : Name) (destino : Name) (path : String) : CoreM Unit := do
  let bytes ← IO.FS.readBinFile path
  let (n,datos) := breve.run (bytes,0)
  let mut t := datos
  let mut p := #[]
  let T := mkConst s
  for j in [:n] do
    let ((c,e),t') := (justificacion T p).run t
    t := t'
    let nom := if j+1=n then destino else Name.num destino j
    let x := mkRawNatLit c
    let tipo := mkApp2 (mkConst ``Sigue) T x
    addDecl (.thmDecl { name:=nom,levelParams:=[],type:=tipo,value:=e })
    p := p.push ⟨x,mkConst nom⟩
  if t.2 != bytes.size then throwError "Longitud de la prueba incorrecta"

elab "#certificar_cadenas " s:ident dst:ident f:str : command => do
  let banco ← liftCoreM (realizeGlobalConstNoOverloadWithInfo s)
  let d := (← getCurrNamespace) ++ dst.getId
  liftCoreM (emitir banco d f.getString)

end Particion592.Nucleo.Generar
