import CargarK
import LocalesK

/-!
# Leer las tablas de variables y las cláusulas locales
-/
open Lean Elab Term
namespace Particion592.Nucleo.Generar

def cabecera : Entrada Expr :=
  return mkApp3 (mkConst ``Cabecera.mk) (← pqt) (← lit) (← lit)

def arbol (α : Expr) (a : Array Expr) (inicio n : Nat) : Expr :=
  if n<2 then mkApp2 (mkConst ``Coleccion.hoja) α a[inicio]!
  else
    let k := n/2
    mkApp3 (mkConst ``Coleccion.rama) α (arbol α a inicio k) (arbol α a (inicio+k) (n-k))
termination_by n
decreasing_by all_goals omega

def texto : Entrada (Nat × Expr) := do
  let n ← breve
  let mut v := []
  for _ in [:n] do
    v := (← pqt)::v
  return (n,lista ``Nat v.reverse)

def locales : Entrada Expr := do
  let n ← breve
  let mut v := #[]
  let mut j := 0
  for _ in [:n] do
    let k ← pqt
    let (r,t) ← texto
    v := v.push (mkApp3 (mkConst ``ReglaLocal.mk) (mkRawNatLit j) k t)
    j := j+(r-1)
  return arbol (mkConst ``ReglaLocal) v 0 n

elab "tomaCabecera% " path:str : term => leer path.getString cabecera
elab "tomaLocales% " path:str : term => leer path.getString locales

end Particion592.Nucleo.Generar
