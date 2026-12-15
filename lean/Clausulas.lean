import TresLecturas

/-!
# Corrección de la regla de deducción de los certificados

Los índices son variables booleanas. Se parte de los literales que se
suponen falsos. Una cláusula de la base de datos obliga a aceptar un
literal si todos sus demás literales se encuentran en la lista de falsos.
La cadena termina con una cláusula que solo tiene literales falsos.
-/

namespace Particion592.Certificados
open Particion592.Reflejo

structure Literal where
  id : Nat
  signo : Bool
  deriving DecidableEq

abbrev Clausula := List Literal
abbrev Tabla := List Clausula

def Literal.opuesto (x : Literal) : Literal := ⟨x.id,!x.signo⟩
def cierto (m : Nat → Prop) (x : Literal) : Prop :=
  if x.signo then m x.id else ¬m x.id

def satisface (m : Nat → Prop) (r : Clausula) := ∃ x ∈ r, cierto m x
def modelo (m : Nat → Prop) (T : Tabla) := ∀ r ∈ T, satisface m r

theorem contrario {m : Nat → Prop} {x : Literal} (h : cierto m x) :
    ¬cierto m x.opuesto := by
  cases x with
  | mk i s =>
    cases s <;> simp [cierto,Literal.opuesto] at h ⊢ <;> assumption

inductive Conflicto (T : Tabla) : Clausula → Prop where
  | todos {c r : Clausula} : r ∈ T → (∀ x ∈ r, x ∈ c) → Conflicto T c
  | uno {c r : Clausula} (q : Literal) :
      r ∈ T → (∀ x ∈ r, x=q ∨ x ∈ c) → Conflicto T (q.opuesto :: c) →
      Conflicto T c

theorem Conflicto.impide {m : Nat → Prop} {T : Tabla} {c : Clausula}
    (p : Conflicto T c) (h : modelo m T) (f : ∀ x ∈ c, ¬cierto m x) : False := by
  induction p with
  | todos i l =>
    obtain ⟨x,hx,e⟩ := h _ i
    exact f x (l _ hx) e
  | uno q i l _ ih =>
    obtain ⟨x,hx,e⟩ := h _ i
    rcases l x hx with rfl|r
    · apply ih
      intro y hy
      rcases List.mem_cons.mp hy with rfl|t
      · exact contrario e
      exact f y t
    exact f x r e

theorem Conflicto.valido {m : Nat → Prop} {T : Tabla} {c : Clausula}
    (p : Conflicto T c) (h : modelo m T) : satisface m c := by
  exact Classical.byContradiction fun no => p.impide h (fun x i e => no ⟨x,i,e⟩)

inductive Traza (base : Clausula → Prop) : Tabla → Prop where
  | inicio : Traza base []
  | origen {T : Tabla} {c : Clausula} : Traza base T → base c → Traza base (c::T)
  | deducida {T : Tabla} {c : Clausula} : Traza base T → Conflicto T c → Traza base (c::T)

theorem Traza.correcta {base : Clausula → Prop} {m : Nat → Prop} {T : Tabla}
    (p : Traza base T) (h : ∀ c, base c → satisface m c) : modelo m T := by
  induction p with
  | inicio => exact fun _ e => by contradiction
  | origen _ i ih =>
    intro c e
    rcases List.mem_cons.mp e with rfl|r
    · exact h c i
    exact ih c r
  | deducida _ l ih =>
    intro c e
    rcases List.mem_cons.mp e with rfl|r
    · exact l.valido ih
    exact ih c r

/-- Hipótesis semánticas sobre una clase. Z puede ser el producto de
todos los tramos permitidos y palabra la inserción de los separadores.
El predicado actúa sobre las variables de una sola cabecera. -/
def Permitida {Z : Type} (palabra : Z → List Nat)
    (pred : Z → Nat → Prop) (D : Nat) (c : Clausula) : Prop :=
  (∀ z, satisface (pred z) c) ∨
  ∃ P : Perfil, P.valido ∧ P.numero ≤ D+3 ∧
    ∀ z, (∀ x ∈ c, ¬cierto (pred z) x) →
      (tres P (palabra z) ∨ tres P (palabra z).reverse)

theorem certificar {Z : Type} {palabra : Z → List Nat} {pred : Z → Nat → Prop}
    {D : Nat} {T : Tabla}
    (p : Traza (Permitida palabra pred D) T) (vacia : [] ∈ T)
    (z : Z) (impar : (palabra z).length%2=1) : realizable (palabra z) D := by
  apply Classical.byContradiction
  intro no
  have ok : modelo (pred z) T := by
    apply p.correcta
    intro c hc
    rcases hc with propia | ⟨P,bien,lim,regla⟩
    · exact propia z
    apply Classical.byContradiction
    intro malo
    have testigo := regla z (fun x hx e => malo ⟨x,hx,e⟩)
    exact no (por_perfil impar bien lim testigo)
  obtain ⟨x,hx,_⟩ := ok [] vacia
  contradiction

theorem cubrir {Z : Type} {palabra : Z → List Nat} {pred : Z → Nat → Prop}
    {D : Nat} {T : Tabla}
    (p : Traza (Permitida palabra pred D) T) (vacia : [] ∈ T)
    {w : List Nat} (impar : w.length%2=1)
    (h : ∃ z, w=palabra z ∨ w.reverse=palabra z) : realizable w D := by
  obtain ⟨z,rfl|e⟩ := h
  · exact certificar p vacia z impar
  apply (simetria impar).mp
  rw [e]
  exact certificar p vacia z (by simpa [← e] using impar)

end Particion592.Certificados

#check Particion592.Certificados.certificar
#print axioms Particion592.Certificados.cubrir
