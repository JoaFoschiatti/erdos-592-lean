import EscalaDisjunta

/-!
# Un sumando indecomponible arbitrario

En el bloque n hay n+1 torres. La posición activada tiene la ley de un
índice libre elegido antes de n. Dos vistas pueden recibir posiciones
distintas en el orden que exijan sus dos ventanas. Toda suma parcial
de alturas es menor que el sumando que se está construyendo.
-/
noncomputable section
open Set Filter Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Interaccion.Espina
open Modelos (semillas)

abbrev Indice (n : ℕ) := Fin (n+1)

def indice (j n : ℕ) : Σ n, Indice n :=
  ⟨n,⟨min j n,Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

def separados : Votos Indice where
  J := semillas.bind fun j => semillas.map (indice j)
  marginal := by
    apply Ultrafilter.eq_of_le
    intro S h
    exact Eventually.of_forall (f:=semillas.toFilter) fun _ => h

theorem orden_elegido : Coordina separados (fun _ m l => l<m) := by
  intro U h W g Z t
  change ∀ᶠ m : ℕ in semillas, ∀ᶠ n : ℕ in semillas, indice m n ∈ U at h
  change ∀ᶠ l : ℕ in semillas, ∀ᶠ n : ℕ in semillas, indice l n ∈ W at g
  obtain ⟨l,gl⟩ := g.exists
  obtain ⟨m,hm,lt⟩ := (h.and ((eventually_gt_atTop l).filter_mono Modelos.libre)).exists
  obtain ⟨n,hn,gn,zn,mn⟩ :=
    (hm.and (gl.and (Eventually.and t ((eventually_gt_atTop m).filter_mono Modelos.libre)))).exists
  exact ⟨n,zn,(indice m n).2,(indice l n).2,hn,gn,by
    change min l n < min m n
    omega⟩

variable {a d ξ : Ord} {M : Type} {A : Base} {e : ℕ → Ord} {u : M → ℕ}

theorem sube_indice (h : Limite e d) : Sube separados d (fun j => e j.2.val) := by
  apply sube_limite h.1 (fun _ => h.2.1 _)
  intro t ht
  change ∀ᶠ m : ℕ in semillas, ∀ᶠ n : ℕ in semillas, t≤e (min m n)
  filter_upwards [h.2.2 t ht] with m hm
  filter_upwards [(eventually_ge_atTop m).filter_mono Modelos.libre] with n mn
  rwa [min_eq_left mn]

def enlazar (h : Limite e d) (l : ∀ n, Lote A a u e (n+1)) :
    Completo A (reunir (fun n => (l n).B)) u d where
  op := eleccion separados (fun n => (l n).B) (fun j => e j.2.val)
    (sube_indice h) (fun j => (l j.1).sistemas.activa j.2)
  dos := by
    intro i a' b p q s t x y f g m r z
    exact orden_elegido.empareja (B:=fun n => (l n).B)
      (x:=fun j => ((l j.1).sistemas.activa j.2).lee p s x)
      (y:=fun j => ((l j.1).sistemas.activa j.2).lee q t y)
      (fun j => ((l j.1).sistemas.activa j.2).zona _ _ _)
      (fun j => ((l j.1).sistemas.activa j.2).zona _ _ _)
      (fun j => ((l j.1).sistemas.activa j.2).valida f ⟨m.izq,m.trans1⟩ _)
      (fun j => ((l j.1).sistemas.activa j.2).valida g ⟨m.der,m.trans2⟩ _)
      (fun n j k lt => (l n).sistemas.dos j k lt f g m r z)

theorem suma_menor (h : Limite e (ω^ξ)) (n : ℕ) : alturas e n < ω^ξ := by
  induction n with
  | zero => exact opow_pos _ omega0_pos
  | succ n ih => exact isPrincipal_add_omega0_opow ξ ih (h.2.1 n)

structure Aumento (A : Base) (a : Ord) (u : M → ℕ) (d : Ord) where
  B : Base
  cabe : Escala (a+d) B
  proceso : Completo A B u d

theorem aumento (o : Mide a A) (u : M → ℕ) (num : (ω^ξ).card ≤ ℵ₀) :
    Nonempty (Aumento A a u (ω^ξ)) := by
  rcases eq_or_ne ξ 0 with rfl|ne
  · rw [opow_zero]
    exact ⟨_,escala_filas o,escalonDoble A u⟩
  have h := isSuccLimit_opow_left isSuccLimit_omega0 ne
  obtain ⟨f,g⟩ := limite_numerable h num
  have c (i : ℕ) := (Ordinal.card_le_card (g.2.1 i).le).trans num
  let l (i : ℕ) := Classical.choice (sistema_finito o u c (i+1))
  refine ⟨_,?_,enlazar g l⟩
  exact escala_union (f:=fun i => a+alturas f (i+1)) (fun i => (l i).orden)
     (fun i => (add_lt_add_iff_left _).mpr (suma_menor g _))

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.aumento
