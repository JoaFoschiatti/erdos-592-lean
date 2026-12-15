import Columnas
import SacarK

/-!
# Certificar la lectura de un producto de lenguajes

Una fila (p,r,j) compara el lenguaje de un tramo con el lenguaje de una
lectura completa. El índice j codifica la lista de los tramos que siguen.
Se avanza con la misma letra en los dos lenguajes. Si se acaba el tramo,
se pasa al siguiente y la lectura completa avanza por el separador 3.
-/
namespace Particion592.Nucleo
open Verificador

def Autorizadas (A : Mundo) : List Nat → Partes → Prop
  | [],[] => True
  | p::l,w::r => ternaria w ∧ A.acepta p w ∧ Autorizadas A l r
  | _,_ => False

def Producto (A : Mundo) (l : List Nat) (r : Nat) :=
  ∀ t : Partes, Autorizadas A l t → A.acepta r (junta t)

structure Control where
  cuenta : Nat
  pred : Nat
  sig : Nat

def apunta (c : Control) : Nat → List Nat → Bool
  | i,[] => i==0
  | i,q::l => 0<i && i<c.cuenta && campo c.pred i==q && apunta c (campo c.sig i) l

abbrev Relacion := Nat → Nat → Nat → Prop

structure Progreso (A : Mundo) (c : Control) (R : Relacion) : Prop where
  avanza : ∀ {p r i}, R p r i → ∀ a, 1≤a → a≤3 → A.salto p a≠0 →
    R (A.salto p a) (A.salto r a) i
  fin : ∀ {p r}, R p r 0 → p.testBit 0 → r.testBit 0
  sigue : ∀ {p r i}, R p r i → p.testBit 0 → 0<i → i<c.cuenta →
    R (campo c.pred i) (A.salto r 3) (campo c.sig i)

variable {A : Mundo} {p q i j r : Nat} {c : Control} {R : Relacion}
    {l s : List Nat} {t v : Partes}

theorem Autorizadas.longitud (e : Autorizadas A l t) : l.length=t.length := by
  induction l generalizing t with
  | nil => cases t <;> first | rfl | contradiction
  | cons x l ih => cases t with
    | nil => contradiction
    | cons w r => exact congrArg Nat.succ (ih e.2.2)

theorem Autorizadas.bien (e : Autorizadas A l t) : ternaria (junta t) := by
  apply junta_valida
  induction l generalizing t with
  | nil => cases t <;> first | contradiction | simp
  | cons x l ih =>
    cases t with
    | nil => contradiction
    | cons w t => exact List.forall_mem_cons.mpr ⟨e.1,ih e.2.2⟩

theorem Progreso.producto (e : Progreso A c R)
    (z : ∀ w, ternaria w → A.acepta 0 w=false)
    (u : R p r i) (j : apunta c i l) : Producto A (p::l) r := by
  intro t a
  cases t with
  | nil => contradiction
  | cons w t =>
    obtain ⟨ok,acep,b⟩ := a
    induction l generalizing i p r w t with
    | nil =>
      cases t with
      | cons => contradiction
      | nil =>
        have p0 : i=0 := eq_of_beq j
        subst i
        rw [junta]
        induction w generalizing p r with
        | nil => exact e.fin u acep
        | cons h w ih =>
          obtain ⟨a,s⟩ := List.forall_mem_cons.mp (show ∀ d ∈ h::w, 1≤d ∧ d≤3 from ok)
          change A.acepta (A.salto p h) w=true at acep
          have n : A.salto p h≠0 := by
            intro m
            rw [m,z w s] at acep;contradiction
          exact ih s acep (e.avanza u h a.1 a.2 n)
    | cons q l ih =>
      cases t with
      | nil => contradiction
      | cons y t =>
        simp only [apunta,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at j
        obtain ⟨⟨⟨pos,lt⟩,rfl⟩,k⟩ := j
        rw [junta]
        induction w generalizing p r with
        | nil =>
          exact ih (e.sigue u acep pos lt) k y t b.1 b.2.1 b.2.2
        | cons h w aux =>
          obtain ⟨a,s⟩ := List.forall_mem_cons.mp (show ∀ d ∈ h::w, 1≤d ∧ d≤3 from ok)
          change A.acepta (A.salto p h) w=true at acep
          have n : A.salto p h≠0 := by
            intro m
            rw [m,z w s] at acep;contradiction
          exact aux (e.avanza u h a.1 a.2 n) s acep

end Particion592.Nucleo
#print axioms Particion592.Nucleo.Progreso.producto
