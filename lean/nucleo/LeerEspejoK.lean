import LadosK
import CargarProdK

namespace Particion592.Nucleo

structure Pliego where
  valor : Nat
  x : Coordenadas
  y : Coordenadas
  d : TernaE
  e : TernaE
  lenguas : Espejos

variable {A M : Mundo} {b mask : Nat} {p : Pliego}

theorem pliego_bien
    (x : Movimientos A b mask p.x p.y p.valor p.d)
    (y : Movimientos A b mask p.y p.x p.valor p.e)
    (e : A.m≤20) (w : A.w=28) (s : sincronas p.d p.e)
    (z : muestraE A p.x p.y p.lenguas)
    (h : Coinciden A M b) : p.lenguas.fiel M :=
  espejos_correctos x y h e w s z

open Lean Elab Term
namespace Generar

def coordenadas : Entrada Expr := do
  let k ← lit
  let u ← lit
  let a ← terna
  return mkApp5 (mkConst ``Coordenadas.mk) k u a (← lit) (← redD)

def pasoE : Entrada Expr := do
  let f ← lit
  let v ← lit
  return mkApp4 (mkConst ``PasoE.mk) f v (← terna) (← redD)

def ternaE : Entrada Expr :=
  return mkApp3 (mkConst ``TernaE.mk) (← pasoE) (← pasoE) (← pasoE)

def espejo : Entrada Expr :=
  return mkApp3 (mkConst ``Espejos.mk) (← pqt) (← lit) (← lit)

def pliego : Entrada Expr := do
  let v ← lit
  let x ← coordenadas
  let y ← coordenadas
  return mkApp6 (mkConst ``Pliego.mk) v x y (← ternaE) (← ternaE) (← espejo)

elab "tomaPliego% " path:str : term => leer path.getString pliego
end Generar
end Particion592.Nucleo
#print axioms Particion592.Nucleo.pliego_bien
