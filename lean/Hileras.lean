import Concierto
import Tuplas

/-!
# Hijos consecutivos de un nodo

Cada hijo lleva su conjunto de señales. Las condiciones de precedencia
solo comparan señales de vistas distintas, de modo que se admiten
repeticiones de un símbolo privado.
-/
noncomputable section
open Filter Set
namespace Particion592.Interaccion
open Reflejo Proceso Tuplas

structure Rama (A : Type) where
  juego : Proceso A
  zona : Banda

variable {A : Type} {S T : Banda} {i a b : Actor} {μ : Ultrafilter A}
  {x y : Rama A} {l t : List (Rama A)}

def Rama.valida (μ : Ultrafilter A) (x : Rama A) :=
  x.juego.senales x.zona ∧ x.juego.transmite μ

def zona : List (Rama A) → Banda
  | [] => ∅
  | x::l => x.zona ∪ zona l

def correcta (μ : Ultrafilter A) (l : List (Rama A)) := ∀ x ∈ l, x.valida μ

def blanca (μ : Ultrafilter A) : Rama A := ⟨mudo μ,∅⟩

theorem blanca_valida (μ : Ultrafilter A) : (blanca μ).valida μ :=
  ⟨mudo_senales _ _,mudo_transmite _⟩

theorem correcta_cons : correcta μ (x::l) ↔ x.valida μ ∧ correcta μ l := by
  simp only [correcta,List.forall_mem_cons]

theorem precede_vacia (S : Banda) : Precede ∅ S := fun _ h => h.elim

theorem precede_a_vacia (S : Banda) : Precede S ∅ := fun _ _ _ e => e.elim

theorem zona_cons {R : Banda} : zona (x::l) ⊆ R ↔ x.zona ⊆ R ∧ zona l ⊆ R :=
  union_subset_iff

def hilera : List (Rama A) → Proceso (List A)
  | [] => da []
  | x::l => x.juego.ligar (fun v => (hilera l).ligar (da ∘ List.cons v))

theorem hilera_senales (h : correcta μ l) : (hilera l).senales (zona l) := by
  induction l with
  | nil => exact trivial
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := correcta_cons.mp h
    exact senales_ligar (senales_mono hx.1 subset_union_left) fun _ =>
      senales_ligar (senales_mono (ih hl) subset_union_right) fun _ => trivial

theorem hilera_transmite (h : correcta μ l) : (hilera l).transmite (serie μ l.length) := by
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := correcta_cons.mp h
    intro P w
    rw [List.length_cons,siguiente] at w
    rw [hilera,cumple_ligar]
    apply hx.2
    filter_upwards [w] with v hv
    rw [cumple_ligar]
    exact ih hl _ hv

abbrev Afin (i a b : Actor) (μ : Ultrafilter A) (x y : Rama A) :=
  Concierto i a b x.zona y.zona μ x.juego y.juego

inductive Paralelas (i a b : Actor) (μ : Ultrafilter A) :
    List (Rama A) → List (Rama A) → Prop where
  | nil : Paralelas i a b μ [] []
  | paso {x y : Rama A} {l t : List (Rama A)} : Afin i a b μ x y →
      Precede x.zona (zona t) → Precede y.zona (zona l) →
      Paralelas i a b μ l t → Paralelas i a b μ (x::l) (y::t)

theorem Paralelas.en_fila (h : Paralelas i a b μ l t) :
    Concierto i a b (zona l) (zona t) (serie μ l.length) (hilera l) (hilera t) := by
  induction h with
  | nil => exact Concierto.valor []
  | @paso x y l t p r s _ ih =>
    exact p.producto
      (x:=fun v => (hilera l).ligar (da ∘ List.cons v))
      (y:=fun v => (hilera t).ligar (da ∘ List.cons v))
      (ν:=fun v => (serie μ l.length).map (List.cons v))
      (fun v => (ih.llevar (List.cons v)).izq)
      (fun v => (ih.llevar (List.cons v)).der)
      r s (Eventually.of_forall fun v => ih.llevar (List.cons v))

/-- Las dos últimas listas son máscaras sobre la sucesión común de
hijos seleccionados. Los huecos físicos se añaden después. -/
inductive Alinea (i a b : Actor) (μ : Ultrafilter A) :
    List (Rama A) → List (Rama A) → List Bool → List Bool → Prop where
  | nil : Alinea i a b μ [] [] [] []
  | izq {x l t p q} : x.valida μ → Exclusiva i a b x.zona →
      Precede x.zona (zona t) → Alinea i a b μ l t p q →
      Alinea i a b μ (x::l) t (true::p) (false::q)
  | der {y l t p q} : y.valida μ → Exclusiva i b a y.zona →
      Precede y.zona (zona l) → Alinea i a b μ l t p q →
      Alinea i a b μ l (y::t) (false::p) (true::q)
  | ambas {x y l t p q} : Afin i a b μ x y →
      Precede x.zona (zona t) → Precede y.zona (zona l) →
      Alinea i a b μ l t p q → Alinea i a b μ (x::l) (y::t) (true::p) (true::q)

variable {p q : List Bool}

theorem Alinea.valida (h : Alinea i a b μ l t p q) : correcta μ l ∧ correcta μ t := by
  induction h with
  | nil => simp [correcta]
  | izq u _ _ _ ih => exact ⟨correcta_cons.mpr ⟨u,ih.1⟩,ih.2⟩
  | der u _ _ _ ih => exact ⟨ih.1,correcta_cons.mpr ⟨u,ih.2⟩⟩
  | ambas h _ _ _ ih => exact ⟨correcta_cons.mpr ⟨⟨h.izq,h.trans1⟩,ih.1⟩,
      correcta_cons.mpr ⟨⟨h.der,h.trans2⟩,ih.2⟩⟩

theorem Alinea.cuenta (h : Alinea i a b μ l t p q) :
    p.length=q.length ∧ cupo p=l.length ∧ cupo q=t.length := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | izq _ _ _ _ ih | der _ _ _ _ ih | ambas _ _ _ _ ih =>
    simp only [List.length_cons,cupo,ih.1,ih.2.1,ih.2.2,and_self]

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Paralelas.en_fila
