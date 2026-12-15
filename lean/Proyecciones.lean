import Capacidad

/-!
# Proyecciones de un número arbitrario de niveles

Los estados de grado n+1 son ultrafiltros sobre las entradas del nivel n.
Se usa una relación inductiva para registrar las dos proyecciones
paralelas que hay que efectuar cuando se retiene o se omite un hijo.
-/

noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Proyecciones
universe u
abbrev O := Ordinal.{0}
variable {Q B : Type u} (T : Arbol Q B) (μ : Ultrafilter B)
abbrev X (n : ℕ) := (torre T μ n).X
abbrev Estado (n : ℕ) := Ultrafilter (X T μ n)

variable {T μ} {n i j k : ℕ}
def proy (y : X T μ (n+1)) : X T μ n :=
  Nivel.Entrada.proj (N:=torre T μ n) y

def hijo (y : X T μ (n+1)) (v : B) : Estado T μ n :=
  Nivel.Entrada.luego (N:=torre T μ n) y v

def media (y : X T μ (n+1)) : Estado T μ n :=
  (torre T μ n).media y

def fuerte (x : Estado T μ n) (a : O) := Cap μ.toFilter (torre T μ n).prior a x

def lugar (x : X T μ n) : Q := (torre T μ n).pos x

theorem hijo_bajar (y : X T μ (n+1+1)) :
    ∀ᶠ v in μ, (hijo y v).map proy = hijo (proy y) v := by
  have h := Nivel.Entrada.compatible (N:=torre T μ (n+1)) y
  filter_upwards [h] with v hv
  apply Ultrafilter.eq_of_le
  exact map_le_iff_le_comap.mpr hv

theorem fuerte_bajar {a : O} {x : Estado T μ (n+1)} (h : fuerte x a) :
    fuerte (x.map proy) a := (torre T μ n).proyectar a x h

theorem fuerte_menor {a b : O} {x : Estado T μ n}
    (h : fuerte x a) (k : b ≤ a) : fuerte x b := by
  unfold fuerte at *
  rw [Cap] at h ⊢
  exact fun s hs => h s (hs.trans_le k)

inductive Ruta (T : Arbol Q B) (μ : Ultrafilter B) :
    {i j : ℕ} → (X T μ j → X T μ i) → (X T μ (j+1) → X T μ (i+1)) → Prop where
  | misma (i : ℕ) : @Ruta T μ i i id id
  | paso {i j : ℕ} {f : X T μ j → X T μ i} {g : X T μ (j+1) → X T μ (i+1)} :
    Ruta T μ f g → @Ruta T μ i (j+1) (f ∘ proy) (g ∘ proy)

namespace Ruta
variable {f : X T μ j → X T μ i} {g : X T μ (j+1) → X T μ (i+1)}
variable {a : O}

theorem hay (T : Arbol Q B) (μ : Ultrafilter B) (le : i ≤ j) :
    ∃ (f : X T μ j → X T μ i) (g : X T μ (j+1) → X T μ (i+1)), Ruta T μ f g := by
  induction j, le using Nat.le_induction with
  | base => exact ⟨_,_,.misma i⟩
  | succ j _ ih =>
    obtain ⟨_,_,r⟩ := ih
    exact ⟨_,_,.paso r⟩

theorem longitud (h : Ruta T μ f g) : i ≤ j := by
  induction h with
  | misma => exact le_rfl
  | paso _ ih => exact Nat.le_succ_of_le ih

theorem anterior (h : Ruta T μ f g) (y : X T μ (j+1)) : proy (g y) = f (proy y) := by
  induction h with
  | misma => rfl
  | paso _ ih => exact ih (proy y)

theorem localizacion (h : Ruta T μ f g) (y : X T μ j) : lugar (f y) = lugar y := by
  induction h with
  | misma => rfl
  | paso _ ih => exact ih (proy y)

theorem conserva (h : Ruta T μ f g) {x : Estado T μ j} (hc : fuerte x a) :
    fuerte (x.map f) a := by
  induction h with
  | misma => rwa [Ultrafilter.map_id]
  | paso r ih =>
    rw [← Ultrafilter.map_map]
    exact ih (fuerte_bajar hc)

theorem al_hijo (h : Ruta T μ f g) (y : X T μ (j+1)) :
    ∀ᶠ v in μ, (hijo y v).map f = hijo (g y) v := by
  induction h with
  | misma => exact Eventually.of_forall fun _ => Ultrafilter.map_id _
  | paso r ih =>
    filter_upwards [hijo_bajar y,ih (proy y)] with v e d
    rw [← Ultrafilter.map_map,e]
    exact d

theorem promediar (h : Ruta T μ f g) (y : X T μ (j+1)) :
    (media y).map f = media (g y) := by
  apply Ultrafilter.eq_of_le
  intro A hA
  change ∀ᶠ v in μ, A ∈ hijo (g y) v at hA
  change ∀ᶠ v in μ, A ∈ (hijo y v).map f
  filter_upwards [h.al_hijo y,hA] with v ev hv
  rwa [ev]

theorem despues (h : Ruta T μ f g) {p : X T μ n → X T μ j}
    {q : X T μ (n+1) → X T μ (j+1)} (k : Ruta T μ p q) : Ruta T μ (f ∘ p) (g ∘ q) := by
  induction k with
  | misma => exact h
  | paso _ ih => exact .paso ih

theorem unica (h : Ruta T μ f g) {p : X T μ j → X T μ i}
    {q : X T μ (j+1) → X T μ (i+1)} (e : Ruta T μ p q) : f=p ∧ g=q := by
  induction h with
  | misma =>
    cases e with
    | misma => exact ⟨rfl,rfl⟩
    | paso t => exact (Nat.not_succ_le_self _ t.longitud).elim
  | paso r ih =>
    cases e with
    | misma => exact (Nat.not_succ_le_self _ r.longitud).elim
    | paso t =>
      obtain ⟨rfl,rfl⟩ := ih t
      exact ⟨rfl,rfl⟩

theorem sucesora (h : Ruta T μ f g) :
    ∃ q : X T μ (j+1+1) → X T μ (i+1+1), Ruta T μ g q := by
  induction h with
  | misma => exact ⟨_,.misma _⟩
  | paso t ih =>
    obtain ⟨q,e⟩ := ih
    exact ⟨_,.paso e⟩

end Ruta
end Particion592.Proyecciones
#print axioms Particion592.Proyecciones.Ruta.al_hijo
#print axioms Particion592.Proyecciones.Ruta.promediar
