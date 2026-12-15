import Escalon

/-!
# Sumas ordenadas y límites de rangos

La primera coordenada del índice determina el bloque físico y siempre
tiene el ultrafiltro libre de referencia. Las coordenadas restantes
permiten elegir qué parte del bloque se activa.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion.Espina
open Proceso Rangos

variable {M : Type} {B : ℕ → Base} {n m : ℕ} {d : Ord}

abbrev Valores (B : ℕ → Base) := Σ k, (B k).V
abbrev inclusion (B : ℕ → Base) (k : ℕ) (v : (B k).V) : Valores B := ⟨k,v⟩

def orden (B : ℕ → Base) (x y : Valores B) :=
  x.1 < y.1 ∨ ∃ n v w, x=inclusion B n v ∧ y=inclusion B n w ∧ (B n).r v w

def medida (B : ℕ → Base) (n : ℕ) := (B n).U.map (inclusion B n)
def lotes (B : ℕ → Base) := Modelos.semillas.bind (medida B)

abbrev reunir (B : ℕ → Base) : Base where
  V := Valores B
  r := orden B
  total := by
    rintro ⟨j,x⟩ ⟨k,y⟩
    rcases lt_trichotomy j k with lt|rfl|lt
    · exact .inr (.inl (.inl lt))
    · rcases (B j).total x y with rfl|t|t
      · exact .inl rfl
      · exact .inr (.inl (.inr ⟨j,x,y,rfl,rfl,t⟩))
      exact .inr (.inr (.inr ⟨j,y,x,rfl,rfl,t⟩))
    exact .inr (.inr (.inl lt))
  U := lotes B
  f x := x.1
  libre := by
    refine ⟨?_,fun _ _ u => .inl u⟩
    intro k
    change ∀ᶠ n : ℕ in Modelos.semillas, ∀ᶠ _ : (B n).V in (B n).U, k < n
    filter_upwards [(eventually_gt_atTop k).filter_mono Modelos.libre] with n e
    exact Eventually.of_forall fun _ => e

def Mide (d : Ord) (A : Base) := Modelos.Medida A.V A.r (ω^d)
def Escala (d : Ord) (A : Base) :=
  ∃ h : Modelos.Escala A.V A.r d, h.nombre=A.f

theorem escala_filas {A : Base} (h : Mide d A) : Escala (d+1) A.filas :=
  ⟨Modelos.ordinaria h,rfl⟩

theorem escala_union {f : ℕ → Ord} (h : ∀ i, Mide (f i) (B i)) (g : ∀ i, f i<d) :
    Escala d (reunir B) := by
  let e : Modelos.Escala (Valores B) (orden B) d := {
    nombre x := x.1
    cota i := ω^(f i)
    codigo x := (h x.1).ind x.2
    menor i := (opow_lt_opow_iff_right one_lt_omega0).mpr (g i)
    cabe x := (h x.1).acotada x.2
    orden := by
      intro x y w
      rcases w with t|⟨i,v,z,rfl,rfl,m⟩
      · exact .inl t
      exact .inr ⟨rfl,(h i).orden _ _ m⟩ }
  exact ⟨e,rfl⟩

/-- La coordenada física n tiene el mismo marginal aun cuando se haya
pedido otro índice del mismo bloque. -/
structure Votos (I : ℕ → Type) where
  J : Ultrafilter (Σ n, I n)
  marginal : J.map Sigma.fst = Modelos.semillas

variable {I : ℕ → Type} {V : Votos I}

theorem Votos.transfiere {F : Set ℕ} (V : Votos I) (h : F ∈ Modelos.semillas) :
    ∀ᶠ j : (Σ n, I n) in V.J, j.1 ∈ F := by
  rw [← V.marginal] at h
  exact h

theorem Votos.desde {p : ℕ → Prop} (V : Votos I)
    (h : ∀ᶠ n in Modelos.semillas, p n) : ∀ᶠ j : (Σ n, I n) in V.J, p j.1 :=
  V.transfiere h

def Sube (V : Votos I) (d : Ord) (e : (Σ n, I n) → Ord) :=
  ∀ (a b c : Ord), 0<a → c < b+a*ω^d →
    ∀ᶠ j in V.J, c < b+a*ω^(e j) ∧ b+a*ω^(e j) ≤ b+a*ω^d

theorem sube_constante (V : Votos I) (d : Ord) : Sube V d (fun _ => d) :=
  fun _ _ _ _ lt => Eventually.of_forall fun _ => ⟨lt,le_refl _⟩

theorem sube_limite (h : Order.IsSuccLimit d) {e : (Σ n, I n) → Ord}
    (menor : ∀ x, e x < d) (g : ∀ t<d, ∀ᶠ j in V.J, t ≤ e j) : Sube V d e := by
  intro a b c ha lt
  have t : 0 < a*ω^d := mul_pos ha (opow_pos _ omega0_pos)
  obtain ⟨v,hv,cv⟩ := (Ordinal.lt_add_iff t.ne').mp lt
  have l := (Ordinal.lt_mul_iff_div_lt ha.ne').mp hv
  obtain ⟨y,u,w⟩ := (lt_opow_of_isSuccLimit omega0_pos.ne' h).mp l
  filter_upwards [g y u] with j hj
  have x := w.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr hj)
  exact ⟨cv.trans_lt ((add_lt_add_iff_left _).mpr ((lt_mul_iff_div_lt ha.ne').mpr x)),
    add_le_add_right (mul_le_mul_right ((opow_le_opow_iff_right one_lt_omega0).mpr
      (menor j).le) _) _⟩

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.sube_limite
