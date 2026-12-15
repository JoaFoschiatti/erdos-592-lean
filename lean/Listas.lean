import Modelos
import Capacidad

/-!
# Escaleras cofinales y terminaciones de una operación épsilon

El valor de la escalera en ordinales superiores al inicial es irrelevante.
Se usa allí la identidad para poder formular la cofinalidad sobre todas
las entradas, como en Capacidad.lean.
-/

noncomputable section
open Set Ordinal Filter
open scoped Ordinal
namespace Particion592.Modelos
universe u
abbrev Ord := Ordinal.{0}

structure Escalera (e : Ord) where
  f : Ord → ℕ → Ord
  cero : ∀ n, f 0 n=0
  baja : ∀ r, 0<r → r ≤ e → ∀ n, f r n < r
  cofinal : Cofinal f

namespace Escalera
variable {e : Ord} {B : Type u}

private def tope (l : ℕ → Ord) (r : Ord) : ℕ → Ord
  | 0 => 0
  | n+1 => if l n < r then max (tope l r n) (l n) else tope l r n

private theorem tope_mono (l : ℕ → Ord) (r : Ord) : Monotone (tope l r) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tope]
  split
  · exact le_max_left _ _
  exact le_rfl

theorem existe (num : ∃ l : ℕ → Ord, ∀ i < e, ∃ n, l n=i) :
    Nonempty (Escalera e) := by
  obtain ⟨l,h⟩ := num
  let f := fun r n => if r≤e then tope l r n else r
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro n
    dsimp [f];rw [ite_eq_left zero_le]
    induction n with
    | zero => rfl
    | succ n ih => rw [tope,ite_eq_right (not_lt_zero),ih]
  · intro r hr le n
    dsimp [f];rw [ite_eq_left le]
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [tope]
      split
      · exact max_lt ih ‹_›
      exact ih
  intro r n t lt
  dsimp [f]
  by_cases q : r ≤ e
  · obtain ⟨k,hk⟩ := h t (lt.trans_le q)
    refine ⟨k+n+1,by omega,?_⟩
    rw [ite_eq_left q]
    apply le_trans _ ((tope_mono l r) (show k+1 ≤ k+n+1 by omega))
    rw [tope,hk,ite_eq_left lt]
    exact le_max_right _ _
  exact ⟨n+1,by omega,by rw [ite_eq_right q]; exact lt.le⟩

variable (D : Escalera e)

def completa : Ord → List (ℕ × B) → Prop
  | r, [] => r=0
  | r, (n,_)::l => 0<r ∧ completa (D.f r n) l

def Lista (B : Type u) := {l : List (ℕ × B) // D.completa e l}

theorem queda {r : Ord} (hr : r ≤ e) (l : List (ℕ × B)) :
    residuo D.f r l ≤ r := by
  induction l generalizing r with
  | nil => exact le_rfl
  | cons q l ih =>
    have h : D.f r q.1 ≤ r := by
      rcases eq_or_ne r 0 with h|h
      · subst r;rw [D.cero]
      exact (D.baja _ (pos_iff_ne_zero.mpr h) hr _).le
    exact (ih (h.trans hr)).trans h

theorem terminable [Nonempty B] {r : Ord} (le : r ≤ e) :
    ∃ l : List (ℕ × B), D.completa r l := by
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    rcases eq_or_ne r 0 with h|h
    · exact ⟨[],h⟩
    have hr := pos_iff_ne_zero.mpr h
    have lt := D.baja _ hr le 0
    obtain ⟨l,hl⟩ := ih _ lt (lt.le.trans le)
    obtain ⟨v⟩ := ‹Nonempty B›
    exact ⟨(0,v)::l,hr,hl⟩

theorem anteponer {r : Ord} (le : r ≤ e) {p l : List (ℕ × B)}
    (hp : 0 < residuo D.f r p) (h : D.completa (residuo D.f r p) l) :
    D.completa r (p++l) := by
  induction p generalizing r with
  | nil => exact h
  | cons a p ih =>
    have hr : 0 < r := hp.trans_le (D.queda le _)
    have ht := D.baja _ hr le a.1
    exact ⟨hr,ih (ht.le.trans le) hp h⟩

theorem terminar [Nonempty B] (q : Sitio B D.f e) :
    ∃ w : D.Lista B, ∃ v l, w.val = q.val.1 ++ [(q.val.2,v)] ++ l := by
  obtain ⟨v⟩ := ‹Nonempty B›
  have hb := D.queda (r:=e) le_rfl q.val.1
  have lt := D.baja _ q.property hb q.val.2
  obtain ⟨l,hl⟩ := D.terminable (B:=B) (lt.le.trans hb)
  refine ⟨⟨q.val.1 ++ (q.val.2,v)::l,D.anteponer le_rfl q.property ?_⟩,v,l,?_⟩
  · exact ⟨q.property,hl⟩
  simp

def fin [Nonempty B] (q : Sitio B D.f e) := (D.terminar q).choose

/-- El primer entero nuevo de una terminación se encuentra por encima
del umbral que se había impuesto a la entrada. -/
theorem supera [Nonempty B] (p : List (ℕ × B)) (k : ℕ)
    (q : Sitio B D.f e) (h : q ∈ cerca D.f e p k) :
    ∃ m v t, k < m ∧ (D.fin q).val = p ++ (m,v)::t := by
  obtain ⟨v,l,hl⟩ := (D.terminar q).choose_spec
  unfold fin
  rcases h with ⟨eq,gt⟩ | ⟨n,a,s,gt,eq⟩
  · exact ⟨q.val.2,v,l,gt,by rw [hl,eq]; simp⟩
  exact ⟨n,a,s++[(q.val.2,v)]++l,gt,by rw [hl,eq]; simp⟩

theorem referencia [Nonempty B] (p : List (ℕ × B)) (U : Ultrafilter (Sitio B D.f e))
    (h : U.toFilter ≤ cono D.f e p) (k : ℕ) :
    ∀ᶠ w : D.Lista B in U.map D.fin, ∃ m v t, k<m ∧ w.val=p++(m,v)::t := by
  apply Ultrafilter.mem_map.mpr
  apply h
  exact ⟨k, fun _ hz => D.supera p k _ hz⟩

end Escalera
end Particion592.Modelos
#print axioms Particion592.Modelos.Escalera.existe
#print axioms Particion592.Modelos.Escalera.referencia
