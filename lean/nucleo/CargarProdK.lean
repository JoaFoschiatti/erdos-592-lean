import LeerPlacasK
import ClausulaPK
import CopiasK

namespace Particion592.Nucleo
open Verificador (Cubre)

def Resuelto (A : Mundo) (R : Cabecera) :=
  ∀ U, Admite A R U → Cubre 15 (concatenar R U)

theorem concluido {M : Mundo} {R : Cabecera} {s t : Banco}
    (e : Sigue (.rama s t) 0)
    (p : Acredita (Excepcion M R) s) (u : Acredita (Excepcion M R) t) :
    Resuelto M R := by
  intro U h
  apply Classical.byContradiction
  intro no
  exact concluye e (acreditar p u) (valores M R U) ⟨U,h,no,rfl⟩

def presenta (M : Mundo) (k datos : Nat) : Mundo :=
  ⟨M.m,M.w,fun i => if i=k then datos else M.banco i⟩

def completar (M : Mundo) (l : Nat) (v : List Nat) : Mundo :=
  ⟨M.m,M.w,fun i => if i≤l then M.banco i else v[i-l-1]?.getD 0⟩

theorem ampliar (M : Mundo) (l : Nat) (v : List Nat) : Amplia M (completar M l v) l :=
  ⟨rfl,rfl,fun i h => by simp [completar,h]⟩

open Lean Elab Term
namespace Generar

def par : Entrada Expr := return mkApp2 (mkConst ``ParEtiquetas.mk) (← lit) (← lit)
def ctl : Entrada Expr := return mkApp3 (mkConst ``Control.mk) (← pqt) (← lit) (← lit)
def org : Entrada Expr := return mkApp3 (mkConst ``Origenes.mk) (← pqt) (← terna) (← ctl)

def producto : Entrada Expr := do
  let mut a := #[← pqt,← lit,← terna,← par]
  for _ in [:5] do a := a.push (← redD)
  a := a.push (← par)
  a := a.push (← terna)
  a := a.push (← redD)
  a := a.push (← redD)
  return mkAppN (mkConst ``TablaProducto.mk) (a.push (← org))

def testigos : Entrada Expr := do
  let k ← breve
  let n ← breve
  let mut a := #[]
  for i in [:n] do
    let (_,l) ← texto
    let (_,s) ← texto
    a := a.push (mkApp4 (mkConst ``Testigo.mk) l s (← entrada) (mkRawNatLit (k+3*i)))
  return arbol (mkConst ``Testigo) a 0 n

elab "tomaProducto% " path:str : term => leer path.getString producto
elab "tomaTestigos% " path:str : term => leer path.getString testigos
elab "tomaNumero% " path:str : term => leer path.getString lit
end Generar
end Particion592.Nucleo
#print axioms Particion592.Nucleo.concluido
