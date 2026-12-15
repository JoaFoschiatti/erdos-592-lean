import MezclarK
import CargarProdK

/-!
# Agrupar segmentos de la sucesión de restas

Las raíces de los certificados de varias tablas se pueden concatenar.
La conclusión de cada una conserva la interpretación del diccionario
común, sin restricciones sobre el reparto de las filas entre tablas.
-/
namespace Particion592.Nucleo
variable {k m n i j x y : Nat} {A : Mundo} {p q : Terna}

def adjunta (k x y : Nat) := corte 1 (32*k) x ||| (y <<< (32*k))

theorem de_adjunta (x y i k : Nat) :
    campo (adjunta k x y) i=if i<k then campo x i else campo y (i-k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : i<k
  · rw [ite_eq_left e,campo_eq,campo_eq]
    simp only [zona,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,adjunta,
      Nat.testBit_or,Nat.testBit_shiftLeft,corte,llenas,Nat.one_mul,
      Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Nat.testBit_and]
    by_cases l : j<32
    · simp [show 32*i+j<32*k by omega,show ¬32*i+j≥32*k by omega]
    simp [l]
  rw [ite_eq_right e,campo_eq,campo_eq]
  simp only [zona,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,adjunta,
    Nat.testBit_or,Nat.testBit_shiftLeft,corte,llenas,Nat.one_mul,
    Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Nat.testBit_and]
  simp [show ¬32*i+j<32*k by omega,show 32*i+j≥32*k by omega,
    show 32*i+j-32*k=32*(i-k)+j by omega]

def anexar (k : Nat) (p q : Terna) : Terna :=
  ⟨adjunta k p.a q.a,adjunta k p.b q.b,adjunta k p.c q.c⟩

theorem sumar (h : Serie A m p) (f : Serie A n q) : Serie A (m+n) (anexar m p q) := by
  intro i hi
  simp only [anexar,de_adjunta]
  by_cases e : i<m
  · simp only [e,ite_true];exact h i e
  simp only [e,ite_false]
  exact f (i-m) (by omega)

structure Lote where
  k : Nat
  p : Terna
def Lote.junto (x y : Lote) : Lote := ⟨x.k+y.k,anexar x.k x.p y.p⟩
def Lote.vale (A : Mundo) (s : Lote) := Serie A s.k s.p
theorem Lote.anexar {x y : Lote} (f : Lote.vale A x) (g : Lote.vale A y) :
    Lote.vale A (x.junto y) := sumar f g

open Lean Elab Term
namespace Generar
def sector : Entrada Expr := do
  let b ← pqt
  let máscara ← lit
  return mkApp3 (mkConst ``Sector.mk) (← grupo) b máscara
elab "tomaSector% " path:str : term => leer path.getString sector
end Generar
end Particion592.Nucleo
#print axioms Particion592.Nucleo.Lote.anexar
