import Espacios
import Mathlib.Data.Nat.Pairing

/-!
# Ramsey para cuatro índices y una aplicación a las parejas de enteros

Se usa un ultrafiltro libre para fijar los colores de las cuatro
disposiciones y se eligen simultáneamente los índices. El cuarto índice
es ficticio para las parejas con primera coordenada común.
-/
noncomputable section
open Filter
namespace Particion592.Modelos.Ramsey

abbrev Pred := ℕ → ℕ → ℕ → ℕ → Prop

def grande (P : Pred) :=
  ∀ᶠ a in semillas, ∀ᶠ b in semillas, ∀ᶠ c in semillas, ∀ᶠ d in semillas, P a b c d

theorem signo (P : Pred) : grande (fun a b c d => P a b c d ↔ grande P) := by
  by_cases h : grande P
  · simp only [h,iff_true]
  have w : grande (fun a b c d => ¬ P a b c d) := by
    unfold grande at *
    simpa only [Ultrafilter.eventually_not] using h
  simpa only [h,iff_false] using w

theorem conj {P Q : Pred} (h : grande P) (v : grande Q) : grande (fun a b c d =>
    P a b c d ∧ Q a b c d) := by
  unfold grande at *
  filter_upwards [h,v] with a ha va
  filter_upwards [ha,va] with b hb vb
  filter_upwards [hb,vb] with c hc vc
  exact hc.and vc

def ant {n : ℕ} (i : Fin n) (j : Fin i.val) : Fin n := ⟨j.val,j.isLt.trans i.isLt⟩

def paso (P : Pred) (n : ℕ) (s : Fin n → ℕ) (t : ℕ) :=
  (∀ᶠ b in semillas, ∀ᶠ c in semillas, ∀ᶠ d in semillas, P t b c d) ∧
  ∀ i : Fin n, s i < t ∧ (∀ᶠ c in semillas, ∀ᶠ d in semillas, P (s i) t c d) ∧
  ∀ j : Fin i.val, (∀ᶠ d in semillas, P (s (ant i j)) (s i) t d) ∧
  ∀ k : Fin j.val, P (s (ant i (ant j k))) (s (ant i j)) (s i) t

theorem se_puede {P : Pred} (h : grande P) (s : ℕ → ℕ) (n : ℕ)
    (ih : ∀ m < n, paso P m (fun i => s i.val) (s m)) :
    ∃ t, paso P n (fun i => s i.val) t := by
  suffices ∀ᶠ t in semillas, paso P n (fun i => s i.val) t from this.exists
  unfold paso
  apply h.and
  rw [eventually_all]
  intro i
  have r := ih _ i.isLt
  refine ((eventually_gt_atTop _).filter_mono libre).and (r.1.and ?_)
  rw [eventually_all]
  intro j
  refine (r.2 j).2.1.and ?_
  rw [eventually_all]
  intro k
  exact ((r.2 j).2.2 k).1

theorem extraer {P : Pred} (h : grande P) : ∃ s : ℕ → ℕ, StrictMono s ∧
    ∀ a b c d, a<b → b<c → c<d → P (s a) (s b) (s c) (s d) := by
  classical
  let elegir := fun (n : ℕ) (g : ∀ i : ℕ, i<n → ℕ) =>
    if e : ∃ y, paso P n (fun i => g i.val i.isLt) y then e.choose else 0
  let s := fun n => Nat.strongRecOn (motive:=fun _ => ℕ) n elegir
  have q (n) : paso P n (fun i => s i.val) (s n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have t := se_puede h s n ih
      have eq : s n = t.choose := by
        rw [show s n = elegir n (fun i _ => s i) from Nat.strongRecOn_eq elegir n]
        exact dite_eq_left t
      rw [eq]
      exact t.choose_spec
  exact ⟨s,fun _ b lt => ((q b).2 ⟨_,lt⟩).1,fun _ _ _ d ab bc cd =>
    (((q d).2 ⟨_,cd⟩).2.2 ⟨_,bc⟩).2 ⟨_,ab⟩⟩

variable {V : Type*} {G : V → V → Prop}

theorem disposiciones (f : ℕ → ℕ → V)
    (tri : ∀ x y z, G x y → G x z → G y z → False) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ a b c d, a<b → b<c → c<d →
      ¬G (f (s a) (s b)) (f (s c) (s d)) ∧
      ¬G (f (s a) (s c)) (f (s b) (s d)) ∧
      ¬G (f (s a) (s d)) (f (s b) (s c)) ∧
      ¬G (f (s a) (s b)) (f (s a) (s c)) := by
  let P : Pred := fun a b c d => G (f a b) (f c d)
  let Q : Pred := fun a b c d => G (f a c) (f b d)
  let R : Pred := fun a b c d => G (f a d) (f b c)
  let T : Pred := fun a b c _ => G (f a b) (f a c)
  obtain ⟨s,h,eq⟩ := extraer (conj (signo P) (conj (signo Q) (conj (signo R) (signo T))))
  have p : ¬grande P := fun u => tri _ _ _
    ((eq 0 1 2 3 (by decide) (by decide) (by decide)).1.mpr u)
    ((eq 0 1 4 5 (by decide) (by decide) (by decide)).1.mpr u)
    ((eq 2 3 4 5 (by decide) (by decide) (by decide)).1.mpr u)
  have q : ¬grande Q := fun u => tri _ _ _
    ((eq 0 1 3 4 (by decide) (by decide) (by decide)).2.1.mpr u)
    ((eq 0 2 3 5 (by decide) (by decide) (by decide)).2.1.mpr u)
    ((eq 1 2 4 5 (by decide) (by decide) (by decide)).2.1.mpr u)
  have r : ¬grande R := fun u => tri _ _ _
    ((eq 0 1 4 5 (by decide) (by decide) (by decide)).2.2.1.mpr u)
    ((eq 0 2 3 5 (by decide) (by decide) (by decide)).2.2.1.mpr u)
    ((eq 1 2 3 4 (by decide) (by decide) (by decide)).2.2.1.mpr u)
  have t : ¬grande T := fun u => tri _ _ _
    ((eq 0 1 2 4 (by decide) (by decide) (by decide)).2.2.2.mpr u)
    ((eq 0 1 3 4 (by decide) (by decide) (by decide)).2.2.2.mpr u)
    ((eq 0 2 3 4 (by decide) (by decide) (by decide)).2.2.2.mpr u)
  refine ⟨s,h,?_⟩
  intro a b c d ab bc cd
  obtain ⟨l,m,n,k⟩ := eq a b c d ab bc cd
  exact ⟨fun v => p (l.mp v),fun v => q (m.mp v),fun v => r (n.mp v),fun v => t (k.mp v)⟩

def inicio (i : ℕ) := 2*i
def fin (i j : ℕ) := 2*Nat.pair i j+1

theorem filas (f : ℕ → ℕ → V)
    (tri : ∀ x y z, G x y → G x z → G y z → False) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i j k l, i < k ∨ (i=k ∧ j<l) →
       ¬ G (f (s (inicio i)) (s (fin i j))) (f (s (inicio k)) (s (fin k l))) := by
  obtain ⟨s,t,y⟩ := disposiciones f tri
  refine ⟨s,t,?_⟩
  intro i j k l h
  have ij : inicio i < fin i j := by
    unfold inicio fin
    have := Nat.left_le_pair i j
    omega
  have kl : inicio k < fin k l := by
    unfold inicio fin
    have := Nat.left_le_pair k l
    omega
  rcases h with u|⟨rfl,u⟩
  · have ik : inicio i < inicio k := by unfold inicio;omega
    by_cases a : fin i j < inicio k
    · exact (y _ _ _ _ ij a kl).1
    have e : inicio k < fin i j := by unfold inicio fin at *;omega
    rcases lt_trichotomy (fin i j) (fin k l) with q|q|q
    · exact (y _ _ _ _ ik e q).2.1
    · unfold fin at q
      have z := (Nat.pair_eq_pair.mp (show Nat.pair i j = Nat.pair k l by omega)).1
      exact (u.ne z).elim
    · exact (y _ _ _ _ ik kl q).2.2.1
  · have jl : fin i j < fin i l := by
      have := Nat.pair_lt_pair_right i u
      unfold fin;omega
    exact (y _ _ _ _ ij jl (Nat.lt_succ_self _)).2.2.2

end Particion592.Modelos.Ramsey
#print axioms Particion592.Modelos.Ramsey.filas
