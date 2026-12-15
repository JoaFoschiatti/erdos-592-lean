import LeerBrutoK
import SacarK

open Lean Elab Term
namespace Particion592.Nucleo

structure Grupo where
  b : Nat
  k : Nat
  mascara : Nat
  t : Terna
  d : Terna
  a : Red
  l : Red
  c : Red
  u : Red
  v : Red
  w : Red
  p : Terna

def deLista (m w : Nat) (b : List Nat) : Mundo :=
  ⟨m,w,fun i => b[i]?.getD 0⟩

namespace Generar

def mundo : Entrada Expr := do
  let m ← pqt
  let w ← pqt
  let b ← breve
  let mut l := []
  for _ in [:b] do l := (← lit)::l
  return mkApp3 (mkConst ``deLista) m w (lista ``Nat l.reverse)

def terna : Entrada Expr := return mkApp3 (mkConst ``Terna.mk) (← lit) (← lit) (← lit)

def redD : Entrada Expr := return ← red (← breve)

def grupo : Entrada Expr := do
  let b ← pqt
  let k ← pqt
  let m ← lit
  let t ← terna
  let d ← terna
  let mut args := #[b,k,m,t,d]
  for _ in [:6] do args := args.push (← redD)
  return mkAppN (mkConst ``Grupo.mk) (args.push (← terna))

elab "tomaMundo% " path:str : term => leer path.getString mundo
elab "tomaGrupo% " path:str : term => leer path.getString grupo

end Generar
end Particion592.Nucleo
