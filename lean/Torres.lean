import DosVotos

/-!
# Torres de cualquier altura numerable

Se conserva la función de paso por una sola rama en cada altura,
incluidas las alturas límite. En este punto la repetición solo se
sincroniza con el paso, nunca con otra repetición.
-/
noncomputable section
open Set Filter Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Interaccion.Espina

variable {a d : Ord} {A B : Base} {M : Type}

def maximos (f : ℕ → Ord) : ℕ → Ord
  | 0 => f 0
  | n+1 => max (maximos f n) (f (n+1))

theorem limite_numerable (h : Order.IsSuccLimit d) (q : d.card ≤ ℵ₀) : ∃ f, Limite f d := by
  obtain ⟨f,e⟩ := Modelos.enumeracion q
  let g := fun n => if f n<d then f n else 0
  have g0 (n) : g n<d := by unfold g;split;assumption;exact h.bot_lt
  have m : Monotone (maximos g) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [maximos]
    exact le_max_left _ _
  refine ⟨maximos g,h,?_,?_⟩
  · intro n
    induction n with
    | zero => exact g0 _
    | succ n ih => rw [maximos];exact max_lt ih (g0 _)
  intro t ht
  obtain ⟨n,z⟩ := e t ht
  have gt : g n=t := by simp [g,z,ht]
  have l : g n ≤ maximos g n := by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [maximos];exact le_max_right _ _
  filter_upwards [(eventually_ge_atTop n).filter_mono Modelos.libre] with k hk
  exact gt.ge.trans (l.trans (m hk))

structure Torre (A : Base) (a : Ord) (u : M → ℕ) (d : Ord) where
  B : Base
  orden : Mide (a+d) B
  funciona : Simple A B u d

def matriz (h : Escala d A) : Mide d A := h.choose.medida

theorem torre_contable (o : Mide a A) (u : M → ℕ) (q : d.card ≤ ℵ₀) :
    Nonempty (Torre A a u d) := by
  induction d using Ordinal.limitRecOn with
  | zero =>
    exact ⟨A,by rw [add_zero];exact o,simpleCero A u⟩
  | add_one d ih =>
    obtain ⟨C,r,s⟩ := ih ((Ordinal.card_le_card le_self_add).trans q)
    refine ⟨C.filas,?_,s.luego (escalon _ _)⟩
    rw [← add_assoc]
    exact matriz (escala_filas r)
  | limit d lim ih =>
    obtain ⟨f,g⟩ := limite_numerable lim q
    let z (i : ℕ) : Torre A a u (f i) :=
      Classical.choice (ih _ (g.2.1 i) ((Ordinal.card_le_card (g.2.1 i).le).trans q))
    let B := fun i => (z i).B
    have t := escala_union (B:=B) (f:=fun i => a+f i) (d:=a+d)
      (fun i => (z i).orden) (fun i => (add_lt_add_iff_left _).mpr (g.2.1 i))
    exact ⟨reunir B,matriz t,Simple.union g (fun i => (z i).funciona)⟩

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.torre_contable
