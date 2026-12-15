import PlacasK
open Lean Elab Term
namespace Particion592.Nucleo.Generar

def nodo : Entrada Expr := return mkApp4 (mkConst ``Nodo.mk) (← lit) (← lit) (← lit) (← lit)

def placa : Entrada Expr := do
  let mut v := #[← pqt]
  for _ in [:4] do v := v.push (← nodo)
  for _ in [:3] do v := v.push (← redD)
  v := v.push (← lit)
  v := v.push (← lit)
  v := v.push (← redD)
  let d := mkApp3 (mkConst ``Menu.mk) (← pqt) (← lit) (← lit)
  return mkAppN (mkConst ``Placa.mk) (v.push d)

def marca : Entrada Expr := do
  let x ← breve
  return if x=0 then mkConst ``Bool.false else mkConst ``Bool.true

def entrada : Entrada Expr := do
  let n ← breve
  let mut l := []
  for _ in [:n] do
    l := (mkApp4 (mkConst ``Orden.mk) (← pqt) (← pqt) (← marca) (← marca))::l
  return mkApp4 (mkConst ``Inicio.mk) (lista ``Orden l.reverse) (← pqt) (← pqt) (← pqt)

def inicios : Entrada Expr := do
  let n ← breve
  let mut v := #[]
  for _ in [:n] do v := v.push (← entrada)
  return arbol (mkConst ``Inicio) v 0 n

elab "tomaPlaca% " path:str : term => leer path.getString placa
elab "tomaInicios% " path:str : term => leer path.getString inicios

end Particion592.Nucleo.Generar
