import Crecimiento

/-!
# Multiplicar rangos antes de cualquier continuación

Se guarda un conjunto de valores admisibles de medida uno para el
ultrafiltro de referencia. Los dominios tras estos valores deben
ser ordenados y tener el rango de la continuación. Las demás ramas
no intervienen al construir el conjunto rojo.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion
open Proceso Rangos

variable {A B X : Type} {μ : Ultrafilter A} {r : A → A → Prop}
    {s : X → X → Prop} {S : Set X} {V : Set A} {f : A → ℕ}
    {a b : Ord} {p : Proceso A} {k : A → Proceso X} {D : A → Set X}

namespace Proceso

theorem ligar_da (p : Proceso A) : p.ligar da = p := by
  induction p with
  | da => rfl
  | elige _ _ ih | consulta _ _ ih | marca _ _ ih => simp only [ligar,ih]

theorem dos_ligar (p : Proceso A) (q : A → Proceso B) (k : B → Proceso X) :
    (p.ligar q).ligar k = p.ligar (fun v => (q v).ligar k) := by
  induction p with
  | da => rfl
  | elige _ _ ih | consulta _ _ ih | marca _ _ ih => simp only [ligar,ih]

theorem ligar_opcion (p : Proceso A) (k : A → Proceso X) :
    (opcion p).ligar k = opcion (p.ligar k) := by
  unfold opcion
  simp only [ligar]
  congr 1
  funext x
  cases x <;> rfl

end Proceso

structure Marco (r : A → A → Prop) (s : X → X → Prop) (S : Set X)
    (D : A → Set X) (V : Set A) (b : Ord) (k : A → Proceso X) : Prop where
  cabe : ∀ v ∈ V, D v ⊆ S
  orden : ∀ v ∈ V, ∀ w ∈ V, r v w → Antes s (D v) (D w)
  vale : ∀ v ∈ V, Rico s (D v) b (k v)

def fibra (V : Set A) (D : A → Set X) (f : A → ℕ) (j : ℕ) :=
  {x | ∃ v ∈ V, f v=j ∧ x ∈ D v}

def Usa (μ : Ultrafilter A) (r : A → A → Prop) (a : Ord) (p : Proceso A) :=
  ∀ ⦃X : Type⦄ ⦃s : X → X → Prop⦄ ⦃S : Set X⦄ ⦃D : A → Set X⦄
    ⦃V : Set A⦄ ⦃b : Ord⦄ ⦃k : A → Proceso X⦄, V ∈ μ → Marco r s S D V b k →
      Rico s S (b+a) (p.ligar k)

def Aporta (μ : Ultrafilter A) (r : A → A → Prop) (f : A → ℕ) (a : Ord) (p : Proceso A) :=
  ∀ ⦃X : Type⦄ ⦃s : X → X → Prop⦄ ⦃S : Set X⦄ ⦃D : A → Set X⦄
    ⦃V : Set A⦄ ⦃b : Ord⦄ ⦃k : A → Proceso X⦄, V ∈ μ → Marco r s S D V b k →
      (b+a=0 → Completa S (p.ligar k)) ∧
      Tramos s S (b+a) (p.ligar k) (fibra V D f)

theorem Marco.reducir (m : Marco r s S D V b k) {Y : Set A} (h : Y ⊆ V) :
    Marco r s S D Y b k where
  cabe v u := m.cabe v (h u)
  orden v u w t := m.orden v (h u) w (h t)
  vale v u := m.vale v (h u)

theorem Marco.dividir (m : Marco r s S D V b k) (e : ∀ v w, f v < f w → r v w) :
    Divide s S (fibra V D f) where
  contiene := by
    rintro _ x ⟨v,h,_,g⟩
    exact m.cabe v h g
  orden := by
    rintro i j lt x ⟨v,hv,rfl,u⟩ y ⟨w,hw,rfl,t⟩
    exact m.orden _ hv _ hw (e _ _ lt) _ u _ t

theorem Aporta.usa (g : Aporta μ r f a p) : Usa μ r a p := by
  intro _ _ _ _ _ _ _ h m
  exact Rico.de_tramos (g h m).2 (g h m).1

theorem Aporta.numerado (g : Aporta μ r f a p) : Numerado r univ a p f := by
  have m : Marco r r univ (fun v => {v}) univ 0 da := {
    cabe := fun _ _ => subset_univ _
    orden := by
      rintro v _ w _ lt x hx y hy
      rwa [mem_singleton_iff.mp hx,mem_singleton_iff.mp hy]
    vale := fun _ _ => .dar rfl }
  obtain ⟨e,t⟩ := g univ_mem m
  have n := t.numerado (f:=f) e (by
    rintro j x ⟨v,_,eq,hx⟩
    rwa [mem_singleton_iff.mp hx])
  simpa only [zero_add,ligar_da] using n

def Libre (μ : Ultrafilter A) (r : A → A → Prop) (f : A → ℕ) :=
  (∀ n, ∀ᶠ v in μ, n < f v) ∧ (∀ v w, f v < f w → r v w)

theorem mudo_aporta (h : Libre μ r f) : Aporta μ r f 0 (mudo μ) := by
  intro X s S D V b k largo m
  rw [add_zero]
  constructor
  · intro eq P estable pr
    have t : ∀ᶠ v in μ, P (k v) := estable.pide pr
    obtain ⟨v,hv,pv⟩ := (Eventually.and largo t).exists
    obtain ⟨x,hx,px⟩ := (m.vale v hv).completa eq P estable pv
    exact ⟨x,m.cabe _ hv hx,px⟩
  apply Tramos.por_dentro (m.dividir h.2)
  intro c lt N P estable pr
  have t : ∀ᶠ v in μ, P (k v) := estable.pide pr
  obtain ⟨v,hv,pv,big⟩ := (Eventually.and largo (t.and (h.1 N))).exists
  exact ⟨_,big,b,lt,le_rfl,k v,pv,(m.vale v hv).subir (fun _ hx => ⟨v,hv,rfl,hx⟩)⟩

def semilla (μ : Ultrafilter ℕ) : Proceso ℕ :=
  consulta μ (fun n => opcion (da n))

theorem semilla_aporta {U : Ultrafilter ℕ} (h : U.toFilter ≤ atTop) :
    Aporta U (· < ·) id 1 (semilla U) := by
  intro X s S D V b k largo m
  have eq : b+1 = Order.succ b := (Order.succ_eq_add_one b).symm
  refine ⟨fun e => (Order.succ_ne_bot b (eq.symm.trans e)).elim,
    m.dividir (fun _ _ t => t),?_⟩
  intro c lt N P estable pr
  have t : ∀ᶠ v in U, P ((opcion (da v)).ligar k) := estable.pide pr
  obtain ⟨v,hv,pv,big⟩ := (Eventually.and largo (t.and
    ((eventually_gt_atTop N).filter_mono h))).exists
  rw [ligar_opcion,ligar] at pv
  rw [eq] at lt ⊢
  exact ⟨_,big,b,Order.le_of_lt_succ lt,Order.lt_succ _,k v,pv,
    (m.vale v hv).subir (fun _ hx => ⟨v,hv,rfl,hx⟩)⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Aporta.numerado
#print axioms Particion592.Interaccion.semilla_aporta
