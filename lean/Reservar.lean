import Riqueza

/-!
# Una prueba finita para cada prolongación de una palabra

El color solo depende de los dos valores, así que se pueden olvidar las
señales ya emitidas. Cada nuevo prefijo preserva las dos alternativas de
la última hoja, ya sea omitir la marca o entregarle el turno al otro.
En un terminal solo queda la entrega definitiva.
-/
noncomputable section
open Set Filter Ordinal
namespace Particion592.Interaccion
open Proceso Rangos

variable {X : Type} {G r : X → X → Prop} {f : X → ℕ}
  {p q : Proceso X} {h k : Lista} {y : Pos X}

def color (G : X → X → Prop) : Meta X X := fun _ _ => G

def Evita (G : X → X → Prop) (p : Proceso X) (y : Pos X) :=
  ¬Vence (color G) (.abierta [] p) y

theorem estable_evitar (G : X → X → Prop) (y : Pos X) : Estable (fun p => Evita G p y) where
  elige u j t := u (vence_elige.mpr ⟨j,t⟩)
  pide u := not_frequently.mp (mt vence_consulta.mpr u)

theorem sin_historia (G : X → X → Prop) (h k : Lista) (p : Proceso X) (y : Pos X) :
    Vence (color G) (.abierta h p) y ↔ Vence (color G) (.abierta k p) y := by
  have eq : salida (color G) h = salida (color G) k := by
    funext a l w
    cases w with
    | cerrada => rfl
    | abierta =>
      have t : detras (color G) a (h++l) = detras (color G) a (k++l) := by
        funext y;cases y <;> rfl
      simp only [salida,t]
  simp only [Vence,eq]

theorem sin_otra_historia (G : X → X → Prop) (h k : Lista) (p q : Proceso X) :
    Vence (color G) (.abierta [] p) (.abierta h q) ↔
    Vence (color G) (.abierta [] p) (.abierta k q) := by
  rw [intercambio,intercambio]
  have e : (fun y => Vence (cambiar (color G)) (.abierta h q) y) =
           (fun y => Vence (cambiar (color G)) (.abierta k q) y) :=
    funext fun y => propext (sin_historia (fun x y => G y x) h k q y)
  rw [e]

theorem reversible (e : ∀ {x y}, G x y → G y x) : cambiar (color G) = color G :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => propext ⟨e,e⟩

theorem pasa_opcion (s : ∀ {x y}, G x y → G y x)
    (h : Evita G (opcion q) (.abierta [] p)) : Evita G p (.abierta [] q) := by
  have u := (estable_evitar G _).parar h
  intro e
  apply u
  rw [pasar,reversible s]
  exact (sin_otra_historia G [] _ p q).mp e

theorem pasa_fin (s : ∀ {x y}, G x y → G y x) {v : X}
    (h : Evita G (da v) (.abierta [] p)) : Evita G p (.cerrada [] v) := by
  intro e
  apply h
  rw [dar_turno,reversible s]
  exact e

/-- El tiempo absoluto determina el orden en que dos caminos se leyeron.
El campo fecha ordena las alternativas de un mismo prefijo. -/
structure Nodo (r : X → X → Prop) (f : X → ℕ) where
  tiempo : ℕ
  fecha : ℕ
  clase : Option ℕ
  sin_clase : clase=none ↔ tiempo=0
  S : Set X
  grado : Ord
  obra : Proceso X
  bordes : ℕ → Set X
  corte : Tramos r S grado obra bordes
  inicio : clase=none → ∀ j, ∀ v ∈ bordes j, f v=j
  nombre : ∀ j, clase=some j → ∀ v ∈ S, f v=j
  llegada : Proceso X
  espera : Pos X
  positivo : 0<grado → llegada=opcion obra ∧ espera=.abierta [] obra
  final : grado=0 → ∃ v, S={v} ∧ llegada=da v ∧ espera=.cerrada [] v

namespace Nodo
variable {u v w : Nodo r f}

def origen {S : Set X} {a : Ord} (h : Numerado r S a p f) (t : 0<a) : Nodo r f where
  tiempo := 0
  fecha := 0
  clase := none
  sin_clase := iff_of_true rfl rfl
  S := S
  grado := a
  obra := p
  bordes := h.2.choose
  corte := h.2.choose_spec.1
  inicio _ := h.2.choose_spec.2
  nombre _ e := by contradiction
  llegada := opcion p
  espera := .abierta [] p
  positivo _ := ⟨rfl,rfl⟩
  final e := (t.ne' e).elim

def Legal (G : X → X → Prop) (L : List (Nodo r f)) : Prop :=
  (∀ u ∈ L, u.clase=none → ¬Duelo (color G) u.obra u.obra) ∧
  (∀ u ∈ L, ∀ v ∈ L, u.tiempo=v.tiempo → u=v) ∧
  ∀ u ∈ L, ∀ v ∈ L, u.tiempo<v.tiempo → u.clase≠v.clase →
     Evita G v.llegada u.espera

theorem legal_origen {S : Set X} {a : Ord} (h : Numerado r S a p f) (t : 0<a)
    (e : ¬Duelo (color G) p p) : Legal G [origen h t] := by
  simp [Legal,origen,e]

theorem responder (e : ∀ {x y}, G x y → G y x) (h : Evita G u.llegada (.abierta [] p)) :
    Evita G p u.espera := by
  rcases eq_or_ne u.grado 0 with l|l
  · obtain ⟨x,_,b,c⟩ := u.final l
    rw [b] at h
    rw [c]
    exact pasa_fin e h
  obtain ⟨a,b⟩ := u.positivo (pos_iff_ne_zero.mpr l)
  rw [a] at h
  rw [b]
  exact pasa_opcion e h

variable {L : List (Nodo r f)}

def exige (G : X → X → Prop) (L : List (Nodo r f)) (u : Nodo r f) (p : Proceso X) :=
  ∀ v : {v // v ∈ L}, (u.clase=none ∨ v.val.clase≠u.clase) → Evita G p v.val.espera

theorem estable (G : X → X → Prop) (L : List (Nodo r f)) (u : Nodo r f) :
    Estable (exige G L u) := by
  have : Finite {v // v ∈ L} := by
    let f : Fin L.length → {v // v ∈ L} := fun j => ⟨L.get j, List.get_mem _ _⟩
    apply Finite.of_surjective f
    rintro ⟨v,hv⟩
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp hv
    exact ⟨j,Subtype.ext eq⟩
  apply Estable.finita
  intro v
  refine ⟨fun w j h => (estable_evitar _ _).elige (w h) j,?_⟩
  intro I F k t
  by_cases h : u.clase=none ∨ v.val.clase≠u.clase
  · exact ((estable_evitar _ _).pide (t h)).mono fun _ a _ => a
  exact Eventually.of_forall fun _ e => (h e).elim

theorem proteger (s : ∀ {x y}, G x y → G y x) (leg : Legal G L) (hu : u ∈ L)
    (g : 0<u.grado) : exige G L u u.obra := by
  rintro ⟨v,hv⟩ e
  have d := u.positivo g
  rcases lt_trichotomy v.tiempo u.tiempo with lt|eq|lt
  · have n : v.clase≠u.clase := by
      rcases e with e|e
      · rw [u.sin_clase.mp e] at lt;omega
      exact e
    have h := leg.2.2 _ hv _ hu lt n
    rw [d.1] at h
    exact (estable_evitar _ _).seguir h
  · have same := leg.2.1 _ hv _ hu eq
    subst v
    have ini : u.clase=none := e.resolve_right (fun m => m rfl)
    change Evita G u.obra u.espera
    rw [d.2]
    exact leg.1 u hu ini
  have ne : u.clase≠v.clase := by
    intro t
    rcases e with e|e
    · have q := v.sin_clase.mp (t.symm.trans e)
      omega
    exact e t.symm
  have h := leg.2.2 _ hu _ hv lt ne
  rw [d.2] at h
  exact responder s h

end Nodo
end Particion592.Interaccion
#print axioms Particion592.Interaccion.Nodo.proteger
