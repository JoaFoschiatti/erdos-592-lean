import Enlazar

/-!
# Decorar una sublista ordenada de hijos

G es un alfabeto de descripciones de un hijo y M es el dato de forma.
El alfabeto debe ser finito al proyectar una consulta sobre todos los
subpedidos, pero la forma puede variar en un conjunto infinito.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Tuplas

variable {G M A : Type} {D : G → Adorno M} {g : G}
  {t : List G} {s : List M} {l : Lista} {u : List (Option M)} {b : List Bool}

def decora (D : G → Adorno M) : List G → List M → Lista → Prop
  | [],m,l => m=[] ∧ l=[]
  | _::_,[],_ => False
  | g::t,m::s,l => ∃ r, D g m r ∧ ∃ w, decora D t s w ∧ l=r++w

def mascara (u : List (Option M)) := u.map Option.isSome

def concuerda (D : G → Adorno M) (t : List G) (b : List Bool) : Adorno (List (Option M)) :=
  fun u l => mascara u=b ∧ decora D t (reducir u) l

theorem largo_decora (h : decora D t s l) : t.length=s.length := by
  induction t generalizing s l with
  | nil => exact congrArg List.length h.1.symm
  | cons g t ih =>
    cases s with
    | nil => contradiction
    | cons m s =>
      obtain ⟨_,_,_,t,_⟩ := h
      exact congrArg Nat.succ (ih t)

theorem largo_mascara (u : List (Option M)) : (mascara u).length=u.length := by
  simp [mascara]

theorem cuenta_mascara (u : List (Option M)) : cupo (mascara u)=(reducir u).length := by
  induction u with
  | nil => rfl
  | cons v u ih =>
    cases v
    · exact ih
    exact congrArg Nat.succ ih

theorem cumple_siempre (p : Proceso A) (P : A → Prop) (h : ∀ v, P v) : p.cumple P := by
  induction p with
  | da => exact h _
  | elige _ _ ih => exact ih
  | consulta _ _ ih => exact Eventually.of_forall ih
  | marca _ _ ih => exact ih

theorem cumple_mono {p : Proceso A} {P Q : A → Prop} (h : ∀ v, P v → Q v)
    (u : p.cumple P) : p.cumple Q := by
  induction p with
  | da => exact h _ u
  | elige _ _ ih => exact fun v => ih v (u v)
  | consulta _ _ ih => exact u.mono ih
  | marca _ _ ih => exact ih u

theorem cuenta_cruda (μ : Ultrafilter A) (p : Aux A (Option M)) (l : List Bool) :
    (Aux.cruda μ p l).cumple (fun x => x.2.length=cupo l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · rw [Aux.cruda,Aux.unir,cumple_ligar,Aux.blanco,cumple]
      exact Eventually.of_forall fun v => (cumple_ligar _ _ _).mpr ih
    rw [Aux.cruda,Aux.unir,cumple_ligar]
    have z (x : A × Option M) :
        ((Aux.cruda μ p l).ligar (fun y => da (x.1::y.1,x.2::y.2))).cumple
          (fun v => v.2.length=cupo (true::l)) := by
      rw [cumple_ligar]
      exact cumple_mono (fun _ h => congrArg Nat.succ h) ih
    exact cumple_siempre p _ z

theorem mascara_omite :
    Compone (Fijo (none : Option M)) (concuerda D t b)
      List.cons (concuerda D t (false::b)) := by
  intro x y l h
  cases x with
  | none =>
    have e : false::mascara y = false::b := h.1
    exact ⟨[],⟨rfl,rfl⟩,l,⟨(List.cons.inj e).2,h.2⟩,rfl⟩
  | some =>
    have e : true::mascara y = false::b := h.1
    simp at e

theorem mascara_marca :
    Compone (Presente (D g)) (concuerda D t b)
      List.cons (concuerda D (g::t) (true::b)) := by
  intro x y l h
  cases x with
  | none =>
    have e : false::mascara y = true::b := h.1
    simp at e
  | some m =>
    have e : true::mascara y = true::b := h.1
    obtain ⟨r,u,w,t,k⟩ := (show decora D (g::_) (m::reducir y) l from h.2)
    exact ⟨r,⟨m,rfl,u⟩,w,⟨(List.cons.inj e).2,t⟩,k⟩

theorem mascara_hueco :
    Compone (Fijo ()) (concuerda D t b) (fun _ y => y) (concuerda D t b) :=
  fun _ _ l h => ⟨[],⟨rfl,rfl⟩,l,h,rfl⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.mascara_marca
