import Filas
import Ordinarias
import Espacios

/-!
# Una operación ordinaria aporta el producto por ω

La primera consulta obtiene todos los índices seleccionados y el
máximo. Al decidir cuántos hijos habrá se puede superar cualquier
cota inferior estricta para el rango de la etapa.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion
open Rangos Proceso Tuplas

variable {A : Type} {μ : Ultrafilter A} {U : Ultrafilter ℕ}
    {r : A → A → Prop} {a b c : Ord} {p : Proceso A} {f : A → ℕ}

def distribuir (t : List ℕ) := plazas (t.getLastD 0 + 1) 0 t.dropLast

theorem distribuir_eq (j : List ℕ) (m : ℕ) :
    distribuir (j++[m]) = plazas (m+1) 0 j := by simp [distribuir]

def abrir (U : Ultrafilter ℕ) (μ : Ultrafilter A) (p : Proceso A) :=
  elige ℕ fun n => consulta (serie U (n+1+1)) fun t => fila μ p (distribuir t)

theorem por_natural (ha : 0<a) (lt : c < b+a*ω) :
    ∃ n : ℕ, c < b+a*((n:Ord)+1) ∧ b+a*((n:Ord)+1) ≤ b+a*ω := by
  obtain ⟨d,hd,le⟩ := (Ordinal.lt_add_iff (mul_pos ha omega0_pos).ne').mp lt
  obtain ⟨u,hu,g⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp hd
  obtain ⟨n,rfl⟩ := lt_omega0.mp hu
  have e : (n:Ord)+1 < ω := by simpa only [Nat.cast_succ] using natCast_lt_omega0 (n+1)
  refine ⟨n,le.trans_lt ((add_lt_add_iff_left _).mpr ?_),add_le_add_right
    (mul_le_mul_right e.le _) _⟩
  exact g.trans_le (mul_le_mul_right le_self_add _)

theorem largo_serie (μ : Ultrafilter A) (n : ℕ) :
    ∀ᶠ l : List A in serie μ n, l.length=n := by
  induction n with
  | zero => rw [serie];exact rfl
  | succ n ih =>
    rw [siguiente]
    exact Eventually.of_forall fun _ => ih.mono fun _ t => congrArg Nat.succ t

theorem indice_grande (lib : U.toFilter ≤ atTop) (n N : ℕ)
    {R : Set (List ℕ)} {W : Set ℕ} (h : R ∈ serie U (n+1)) (w : W ∈ U) :
    ∃ (j : List ℕ) (m : ℕ), j.length=n ∧ N<m ∧ Rango 0 (m+1) j ∧ j++[m] ∈ R ∧ m ∈ W := by
  obtain ⟨l,⟨j,m,len,big,rfl⟩,⟨_,pw,_⟩,v⟩ :=
    ((maximo U (inter_mem w ((eventually_gt_atTop N).filter_mono lib)) n).and
      ((creciente lib (n+1) N).and h)).exists
  obtain ⟨ord,_,lt⟩ := List.pairwise_append.mp pw
  refine ⟨j,m,len,big.2,⟨ord,fun _ _ => Nat.zero_le _,?_⟩,v,big.1⟩
  intro y hy
  have t : y<m := lt y hy m List.mem_cons_self
  omega

theorem abrir_aporta (lib : U.toFilter ≤ atTop) (e : Libre μ r f)
    (ha : 0<a) (u : Usa μ r a p) :
    Aporta (padron U μ) (Modelos.por_longitud r) List.length (a*ω) (abrir U μ p) := by
  intro X s S D V b k largo caja
  have pos : 0 < b+a*ω := (mul_pos ha omega0_pos).trans_le le_add_self
  refine ⟨fun z => (pos.ne' z).elim,Tramos.por_dentro (caja.dividir (fun _ _ t => .inl t)) ?_⟩
  intro c lt N P h r0
  obtain ⟨n,l,z⟩ := por_natural ha lt
  let R := {t | P ((fila μ p (distribuir t)).ligar k)}
  let W := {m | V ∈ serie μ (m+1)}
  have hR : R ∈ serie U (n+1+1) := h.pide (h.elige r0 n)
  have hW : W ∈ U := largo
  obtain ⟨j,m,len,big,ok,t,w⟩ := indice_grande lib _ N hR hW
  rw [show j++[m] ∈ R ↔ P ((fila μ p (distribuir (j++[m]))).ligar k) from Iff.rfl,
    distribuir_eq] at t
  refine ⟨m+1,Nat.lt_succ_of_lt big,_,l,z,_,t,?_⟩
  have u' := usa_fila u e (plazas (m+1) 0 j)
  rw [plazas_largo,cuenta_plazas ok,len,Nat.cast_succ] at u'
  apply u' (V:=V ∩ {l | l.length=m+1}) (D:=D) (inter_mem w (largo_serie μ _))
  refine ⟨?_,?_,fun _ h => caja.vale _ h.1⟩
  · intro x hx y hy
    exact ⟨x,hx.1,hx.2,hy⟩
  intro x hx y hy d
  exact caja.orden _ hx.1 _ hy.1 (.inr ⟨Eq.trans hx.2 (Eq.symm hy.2),d⟩)

theorem abrir_libre (lib : U.toFilter ≤ atTop) (μ : Ultrafilter A) (r : A → A → Prop) :
    Libre (padron U μ) (Modelos.por_longitud r) List.length := by
  refine ⟨?_,fun _ _ h => .inl h⟩
  intro n
  change ∀ᶠ m in U, ∀ᶠ l : List A in serie μ (m+1), n<l.length
  filter_upwards [(eventually_gt_atTop n).filter_mono lib] with m hm
  filter_upwards [largo_serie μ (m+1)] with l hl
  omega

end Particion592.Interaccion
#print axioms Particion592.Interaccion.abrir_aporta
