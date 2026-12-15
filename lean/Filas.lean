import Aportes
import Huecos

/-!
# Rango de una sucesión de hijos con huecos

Las posiciones auxiliares se separan del valor del hijo. La misma
máscara permitirá, en el paso de proyección, borrar cualquier parte
de la selección conservando el orden de lo que quedó.
-/
noncomputable section
open Set Filter Ordinal
namespace Particion592.Interaccion
open Rangos Proceso Tuplas

variable {A : Type} {μ : Ultrafilter A} {r : A → A → Prop}
  {a b : Ord} {p q : Proceso A} {t : Proceso (List A)} {n : ℕ}

/-- Una cabecera y una fila restante, leídas en ese orden. -/
def anteponer (p : Proceso A) (t : Proceso (List A)) :=
  p.ligar fun v => t.ligar (da ∘ List.cons v)

theorem Usa.preponer (x : Usa μ r a p) (y : Usa (serie μ n) (List.Lex r) b t) :
    Usa (serie μ (n+1)) (List.Lex r) (b+a) (anteponer p t) := by
  intro X s S D V c k h m
  rw [anteponer,dos_ligar,← add_assoc]
  let W := {v | ∀ᶠ w in serie μ n, v::w ∈ V}
  let H := fun v => {z | ∃ w, v::w ∈ V ∧ z ∈ D (v::w)}
  have hw : W ∈ μ := h
  refine x (D:=H) hw ⟨?_,?_,?_⟩
  · rintro v _ z ⟨w,u,g⟩
    exact m.cabe _ u g
  · rintro v _ w _ lt z ⟨l,u,g⟩ z' ⟨l',u',g'⟩
    exact m.orden _ u _ u' (.rel lt) z g z' g'
  intro v hv
  rw [dos_ligar]
  apply y (V:={l | v::l ∈ V}) (D:=fun l => D (v::l)) hv
  refine ⟨fun l hl z hz => ⟨l,hl,hz⟩,?_,fun _ e => m.vale _ e⟩
  exact fun _ u _ u' w => m.orden _ u _ u' (.cons w)

theorem usa_vacia (μ : Ultrafilter A) (r : A → A → Prop) :
    Usa (serie μ 0) (List.Lex r) 0 (da []) := by
  intro X s S D V c k h m
  rw [add_zero]
  exact (m.vale [] h).subir (m.cabe _ h)

def fila (μ : Ultrafilter A) (p : Proceso A) : List Bool → Proceso (List A)
  | [] => da []
  | b::u => anteponer (if b then p else mudo μ) (fila μ p u)

theorem usa_fila {f : A → ℕ} (u : Usa μ r a p) (e : Libre μ r f) (l : List Bool) :
    Usa (serie μ l.length) (List.Lex r) (a * (cupo l : Ord)) (fila μ p l) := by
  induction l with
  | nil => simpa only [cupo,Nat.cast_zero,mul_zero,fila,List.length_nil] using usa_vacia μ r
  | cons b l ih =>
    rw [List.length_cons,fila]
    cases b
    · simpa only [cupo,add_zero, Bool.false_eq_true,↓reduceIte] using (mudo_aporta e).usa.preponer ih
    simpa only [cupo,Nat.cast_succ,mul_add,mul_one,↓reduceIte] using u.preponer ih

def plazas : ℕ → ℕ → List ℕ → List Bool
  | 0,_,_ => []
  | n+1,k,[] => false :: plazas n (k+1) []
  | n+1,k,m::j => if k=m then true :: plazas n (k+1) j
      else false :: plazas n (k+1) (m::j)

theorem plazas_largo (n k : ℕ) (j : List ℕ) : (plazas n k j).length=n := by
  induction n generalizing k j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | nil => rw [plazas,List.length_cons,ih]
    | cons => rw [plazas];split <;> rw [List.length_cons,ih]

def Rango (k n : ℕ) (j : List ℕ) :=
  j.Pairwise (· < ·) ∧ (∀ v ∈ j, k≤v) ∧ ∀ v ∈ j, v<k+n

variable {k m : ℕ} {j : List ℕ}

theorem Rango.subir (h : Rango k (n+1) j) (u : k ∉ j) : Rango (k+1) n j := by
  refine ⟨h.1,fun v hv => Nat.lt_of_le_of_ne (h.2.1 v hv)
    (fun e => u (e.symm ▸ hv)),?_⟩
  intro v hv
  have t := h.2.2 v hv
  omega

theorem Rango.cabeza (h : Rango k (n+1) (m::j)) (u : k ∈ m::j) :
    k=m ∧ k ∉ j ∧ Rango (k+1) n j := by
  obtain ⟨lt,t⟩ := List.pairwise_cons.mp h.1
  have a := h.2.1 _ List.mem_cons_self
  have e := (List.mem_cons.mp u).resolve_right fun f => (not_lt_of_ge a) (lt k f)
  subst m
  refine ⟨rfl,fun q => (lt_irrefl _ (lt _ q)),t,lt,?_⟩
  intro v hv
  have g := h.2.2 v (List.mem_cons_of_mem _ hv)
  omega

theorem plazas_fuera (h : k ∉ j) : plazas (n+1) k j = false :: plazas n (k+1) j := by
  cases j with
  | nil => rfl
  | cons => rw [plazas,ite_eq_right (not_or.mp (mt List.mem_cons.mpr h)).1]

theorem cuenta_plazas (h : Rango k n j) : cupo (plazas n k j) = j.length := by
  induction n generalizing k j with
  | zero =>
    cases j with
    | nil => rfl
    | cons m j =>
      have e := h.2.1 _ List.mem_cons_self
      have t := h.2.2 _ List.mem_cons_self
      omega
  | succ n ih =>
    by_cases u : k ∈ j
    · cases j with
      | nil => contradiction
      | cons m j =>
        obtain ⟨rfl,_,t⟩ := h.cabeza u
        rw [plazas,ite_eq_left rfl,cupo,ih t,List.length_cons]
    rw [plazas_fuera u,cupo,ih (h.subir u)]

end Particion592.Interaccion
#print axioms Particion592.Interaccion.usa_fila
#print axioms Particion592.Interaccion.cuenta_plazas
