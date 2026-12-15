import Equivalencia
import Familias

/-!
# Rango de un proceso que deja decidir qué marcas conservar

Una etapa se detiene justo antes de la opción de pasar o no el turno.
El rango mide las posibilidades restantes en el sentido de la prueba
del tipo de orden. Las condiciones estables son los ensayos finitos
que se imponen al comenzar una etapa.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion
open Proceso Rangos

abbrev Ord := Ordinal.{0}
variable {A X : Type} {p q : Proceso X} {r : X → X → Prop} {S T : Set X}
  {a b c : Ord} {B : ℕ → Set X} {P : Proceso X → Prop}

def pausa : Senal := ⟨0,0,false,fun _ => true⟩

def opcion (p : Proceso X) : Proceso X :=
  elige Bool fun u => if u then marca pausa p else p

structure Estable (P : Proceso X → Prop) : Prop where
  elige : ∀ {I : Type} {f : I → Proceso X}, P (.elige I f) → ∀ j, P (f j)
  pide : ∀ {I : Type} {F : Filter I} {f : I → Proceso X},
    P (.consulta F f) → ∀ᶠ j in F, P (f j)

theorem Estable.seguir (e : Estable P) (u : P (opcion p)) : P p := e.elige u false

theorem Estable.parar (e : Estable P) (u : P (opcion p)) : P (.marca pausa p) :=
  e.elige u true

theorem Estable.finita {I : Type 1} [Finite I] {f : I → Proceso X → Prop}
    (h : ∀ i, Estable (f i)) : Estable (fun p => ∀ i, f i p) where
  elige e j i := (h i).elige (e i) j
  pide e := eventually_all.mpr (fun i => (h i).pide (e i))

def Completa (S : Set X) (p : Proceso X) :=
  ∀ P, Estable P → P p → ∃ v ∈ S, P (da v)

structure Divide (r : X → X → Prop) (S : Set X) (B : ℕ → Set X) : Prop where
  contiene : ∀ n, B n ⊆ S
  orden : ∀ m n, m<n → Antes r (B m) (B n)

def Rico (r : X → X → Prop) (S : Set X) (a : Ord) (p : Proceso X) : Prop :=
  (a=0 → Completa S p) ∧ ∃ B, Divide r S B ∧
    ∀ b < a, ∀ N : ℕ, ∀ P, Estable P → P p →
      ∃ j > N, ∃ c, b≤c ∧ ∃ _ : c<a, ∃ q, P (opcion q) ∧ Rico r (B j) c q
termination_by a
decreasing_by assumption

structure Tramos (r : X → X → Prop) (S : Set X) (a : Ord) (p : Proceso X)
    (B : ℕ → Set X) : Prop extends Divide r S B where
  avanza : ∀ b < a, ∀ N : ℕ, ∀ P, Estable P → P p →
    ∃ j > N, ∃ c, b≤c ∧ ∃ _ : c<a, ∃ q, P (opcion q) ∧ Rico r (B j) c q

theorem Rico.completa (h : Rico r S a p) (e : a=0) : Completa S p := by
  rw [Rico] at h
  exact h.1 e

theorem Rico.tramos (h : Rico r S a p) : ∃ B, Tramos r S a p B := by
  rw [Rico] at h
  obtain ⟨B,t,d⟩ := h.2
  exact ⟨B,t,d⟩

theorem Rico.de_tramos (h : Tramos r S a p B) (k : a=0 → Completa S p) : Rico r S a p := by
  rw [Rico]
  exact ⟨k,B,h.toDivide,h.avanza⟩

theorem Rico.cero (h : Completa S p) : Rico r S 0 p := by
  rw [Rico]
  refine ⟨fun _ => h,fun _ => ∅,⟨fun _ => empty_subset _,?_⟩,?_⟩
  · intro _ _ _ _ hx
    contradiction
  intro b lt
  exact (not_lt_zero lt).elim

theorem Rico.dar {v : X} (h : v ∈ S) : Rico r S 0 (da v) :=
  .cero fun _ _ e => ⟨v,h,e⟩

theorem Rico.subir (h : Rico r S a p) (t : S ⊆ T) : Rico r T a p := by
  obtain ⟨B,u⟩ := h.tramos
  apply de_tramos (B:=B) ⟨⟨fun n => (u.contiene n).trans t,u.orden⟩,u.avanza⟩
  intro e P z k
  obtain ⟨v,hv,d⟩ := h.completa e P z k
  exact ⟨v,t hv,d⟩

/-- Antes de la próxima hoja se puede realizar cualquier cantidad de
trabajo sin marcas, con tal de dejar rango estrictamente mayor que b.
Los bloques de la primera respuesta fijan el orden de las alternativas. -/
theorem Tramos.por_dentro (l : Divide r S B)
    (h : ∀ b < a, ∀ N : ℕ, ∀ P, Estable P → P p →
      ∃ j > N, ∃ c, b<c ∧ c≤a ∧ ∃ q, P q ∧ Rico r (B j) c q) : Tramos r S a p B := by
  refine ⟨l,?_⟩
  intro b lt N P e z
  obtain ⟨j,big,c,low,hi,q,pq,g⟩ := h _ lt N P e z
  obtain ⟨D,t⟩ := g.tramos
  obtain ⟨i,_,d,u,v,w,k,rw⟩ := t.avanza b low 0 P e pq
  exact ⟨j,big,d,u,v.trans_le hi,w,k,rw.subir (t.contiene i)⟩

def Numerado (r : X → X → Prop) (S : Set X) (a : Ord) (p : Proceso X) (f : X → ℕ) :=
  Rico r S a p ∧ ∃ B, Tramos r S a p B ∧ ∀ j, ∀ v ∈ B j, f v=j

theorem Tramos.numerado {f : X → ℕ} (t : Tramos r S a p B)
    (h : a=0 → Completa S p) (n : ∀ j, ∀ v ∈ B j, f v=j) : Numerado r S a p f :=
  ⟨.de_tramos t h,B,t,n⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Tramos.por_dentro
