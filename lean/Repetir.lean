import ListasActivas

/-!
# Repeticiones de una etiqueta privada

En un frente solo la ley de la primera consulta depende del estado de
llegada. Su continuación depende de la entrada recibida. Esto permite
fijar una oferta que sigue siendo válida al cambiar de estado.
-/
noncomputable section
open Set Filter Ordinal
namespace Particion592.Interaccion
open Proyecciones Proceso

structure Frente {Q A : Type} (T : Arbol Q A) (μ : Ultrafilter A) (B : Type) where
  nivel : ℕ
  zona : Banda
  despues : X T μ nivel → Proceso B

namespace Frente

variable {Q A B V : Type} {T : Arbol Q A} {μ : Ultrafilter A} {n j : ℕ} {r : O}
   {C : Cierre T B} {L R : Frente T μ B} {H : Rama A} {x : Estado T μ n}

def corre (L : Frente T μ B) (x : Estado T μ n) (h : L.nivel≤n) : Proceso B :=
  consulta (medir x h) L.despues

structure Valido (C : Cierre T B) (L : Frente T μ B) : Prop where
  zona : ∀ y, (L.despues y).senales L.zona
  transmite : ∀ {n : ℕ} (x : Estado T μ n) (h : L.nivel≤n),
    activo x → (L.corre x h).transmite (terminado C x)

theorem Valido.emite (e : Valido C L) (h : L.nivel≤n) :
    (L.corre x h).senales L.zona := e.zona

def fin (C : Cierre T B) (μ : Ultrafilter A) : Frente T μ B :=
  ⟨0,∅,fun y => da (C.fin (lugar y))⟩

theorem fin_valido (C : Cierre T B) (μ : Ultrafilter A) : Valido C (fin C μ) where
  zona _ := trivial
  transmite := by
    intro n x h _ P e
    rw [← termino_cambia C x h] at e
    exact e

/-- Tras el primer hijo privado se puede solicitar otro con la misma
etiqueta. Se pide que disminuya la altura física. En la opción de parar
se pasa directamente a la siguiente etiqueta o a la terminación. -/
def repetir (L : Frente T μ B) (h : L.nivel≤n) (H : Rama A)
    (r : O) (x : Estado T μ n) : Proceso B :=
  elige Bool fun mas =>
    if mas then consulta (repeticion x) (fun y =>
      if T.altura (lugar y) < r then
        H.juego.ligar (fun v => repetir L h H (T.altura (lugar y)) (hijo y v))
      else imposible)
    else L.corre x h
termination_by r
decreasing_by assumption

theorem repetir_emite (e : Valido C L) (h : L.nivel≤n) (d : H.valida μ) :
    (L.repetir h H r x).senales (H.zona ∪ L.zona) := by
  induction r using WellFoundedLT.induction generalizing x with
  | ind r ih =>
    rw [repetir,senales]
    intro mas
    cases mas
    · exact senales_mono (e.emite h) subset_union_right
    change ∀ y : X T μ (n+1), _
    intro y
    dsimp only
    split
    · exact senales_ligar (senales_mono d.1 subset_union_left) (fun _ => ih _ ‹_›)
    exact imposible_senales _

theorem repetir_transmite (e : Valido C L) (h : L.nivel≤n) (d : H.valida μ)
    (a : activo x) (b : debajo x r) : (L.repetir h H r x).transmite (terminado C x) := by
  intro P u
  induction r using WellFoundedLT.induction generalizing x with
  | ind r ih =>
    rw [repetir,cumple]
    intro mas
    cases mas
    · exact e.transmite x h a P u
    simp only [↓reduceIte,cumple]
    have z : {y : X T μ n | P (C.fin (lugar y))} ∈ x := u
    filter_upwards [repite_permite C b z] with y hy
    rw [ite_eq_left hy.1,cumple_ligar]
    apply d.2
    filter_upwards [hy.2] with v hv
    exact ih _ hy.1 hv.1.1 hv.1.2 hv.2

def privado (L : Frente T μ B) (h : L.nivel≤j) (H : Rama A) : Frente T μ B :=
  ⟨j+1, H.zona ∪ L.zona, fun y => H.juego.ligar (fun v =>
    L.repetir h H (T.altura (lugar y)) (hijo y v))⟩

def compartido (L : Frente T μ B) (h : L.nivel≤j) (H : Rama A) : Frente T μ B :=
  ⟨j+1, H.zona ∪ L.zona, fun y => H.juego.ligar (fun v =>
    L.corre (hijo y v) h)⟩

theorem primer_hijo {f : X T μ (j+1) → A → Proceso B}
    (g : j+1≤n) (d : H.valida μ) (a : activo x)
    (t : ∀ y v, real y v → (f y v).transmite (terminado C (hijo y v))) :
    (consulta (medir x g) fun y => H.juego.ligar (f y)).transmite (terminado C x) := by
  intro P u
  have z : {w : X T μ j | P (C.fin (lugar w))} ∈ medir x (Nat.le_of_succ_le g) := by
    rw [← termino_cambia C x (Nat.le_of_succ_le g)] at u
    exact u
  rw [cumple]
  filter_upwards [especial_permite C a g z] with y hy
  rw [cumple_ligar]
  apply d.2
  filter_upwards [hy] with v hv
  exact t _ _ hv.1 P hv.2

theorem Valido.privado (e : Valido C L) (h : L.nivel≤j) (d : H.valida μ) :
    Valido C (L.privado h H) where
  zona _ := senales_ligar (senales_mono d.1 subset_union_left) (fun _ => repetir_emite e h d)
  transmite := by
    intro n x g a
    exact primer_hijo (x:=x) (j:=j)
      (f:=fun y v => L.repetir h H (T.altura (lugar y)) (hijo y v)) g d a
      (fun _ _ hv => repetir_transmite e h d hv.1 hv.2)

theorem Valido.compartido (e : Valido C L) (h : L.nivel≤j) (d : H.valida μ) :
    Valido C (L.compartido h H) where
  zona _ := senales_ligar (senales_mono d.1 subset_union_left)
    (fun _ => senales_mono (e.emite h) subset_union_right)
  transmite := by
    intro n x g a
    exact primer_hijo (x:=x) (j:=j)
      (f:=fun y v => L.corre (hijo y v) h) g d a
      (fun _ _ hv => e.transmite _ h hv.1)

end Frente
end Particion592.Interaccion
#print axioms Particion592.Interaccion.Frente.repetir_transmite
#print axioms Particion592.Interaccion.Frente.Valido.privado
