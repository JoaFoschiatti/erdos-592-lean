import Capacidad

/-!
# Posiciones favorables y predicciones finitas

Los árboles están bien fundados, sin cota uniforme en el número de turnos.
Cada pedido del primer jugador tiene un filtro de respuestas del segundo.
Un filtro impropio es admisible: corresponde a un pedido que no se puede
hacer favorable. Las dependencias numéricas se incorporan a la posición.
-/

noncomputable section
open Set Filter
namespace Particion592.Partidas
universe u v w

variable {V : Type v} {E : Type w} {Y : Type u}

inductive Juego (V : Type v) : Type (max v (u+1)) where
  | fin (valor : V)
  | turno (I : Type u) (R : I → Type u) (L : (i : I) → Filter (R i))
      (sigue : (i : I) → R i → Juego V)

def favorable (P : V → Prop) : Juego.{u,v} V → Prop
  | .fin x => P x
  | .turno _ _ L sigue => ∃ i, ∃ᶠ y in L i, favorable P (sigue i y)

/-- Un plan fija un pedido y un ultrafiltro que refina sus respuestas.
La elección de los pedidos posteriores puede depender de todas las
respuestas recibidas. -/
inductive Plan : Juego.{u,v} V → Type (max v (u+1)) where
  | descartar (J : Juego.{u,v} V) : Plan J
  | terminal (x : V) : Plan (.fin x)
  | avanzar {I : Type u} {R : I → Type u} {L : (i : I) → Filter (R i)}
      {sigue : (i : I) → R i → Juego.{u,v} V}
      (i : I) (U : Ultrafilter (R i)) (refina : U.toFilter ≤ L i)
      (sig : ∀ y, Plan (sigue i y)) : Plan (.turno I R L sigue)

def gana (P : V → Prop) : {J : Juego.{u,v} V} → Plan J → Prop
  | _, .descartar _ => False
  | _, .terminal x => P x
  | _, .avanzar _ U _ sig => ∀ᶠ y in U, gana P (sig y)

theorem favorable_iff {P : V → Prop} {J : Juego.{u,v} V} :
    favorable P J ↔ ∃ s : Plan J, gana P s := by
  classical
  induction J with
  | fin x =>
    constructor
    · intro h
      exact ⟨.terminal _,h⟩
    · rintro ⟨s,xs⟩
      cases s with
      | terminal => exact xs
      | descartar => exact (show False from xs).elim
  | turno I R L sigue ih =>
    rw [favorable]
    constructor
    · rintro ⟨i,h⟩
      let A := {y | favorable P (sigue i y)}
      have : (L i ⊓ 𝓟 A).NeBot := frequently_iff_neBot.mp h
      obtain ⟨U,hU⟩ := Ultrafilter.exists_le (L i ⊓ 𝓟 A)
      have ha : A ∈ U := le_principal_iff.mp (le_inf_iff.mp hU).2
      let s := fun y => if q : y ∈ A then ((ih i y).mp q).choose
                        else Plan.descartar (sigue i y)
      refine ⟨.avanzar i U (le_inf_iff.mp hU).1 s,?_⟩
      rw [gana]
      filter_upwards [ha] with y hy
      dsimp [s]
      rw [dite_eq_left hy]
      exact ((ih i y).mp hy).choose_spec
    · rintro ⟨s,h⟩
      cases s with
      | descartar => exact (show False from h).elim
      | avanzar i U le sig =>
        rw [gana] at h
        exact ⟨i,(h.frequently.mono fun y e => (ih i y).mpr ⟨sig y,e⟩).filter_mono le⟩

theorem desfavorable {P : V → Prop} {I : Type u} {R : I → Type u}
    {L : (i : I) → Filter (R i)} {s : (i : I) → R i → Juego.{u,v} V}
    (h : ¬favorable P (.turno I R L s)) (i : I) :
    ∀ᶠ y in L i, ¬favorable P (s i y) := by
  rw [← not_frequently]
  intro e
  apply h
  rw [favorable]
  exact ⟨i,e⟩

/-- La predicción no cambia el plan, ni siquiera los pedidos que todavía
no se han emitido. No hace falta que V sea finito. -/
theorem predecir [Finite E] (dato : V → E) {P : V → Prop} {J : Juego.{u,v} V}
    {s : Plan J} (h : gana P s) :
    ∃ e, gana (fun v => P v ∧ dato v = e) s := by
  induction s with
  | descartar => exact (show False from h).elim
  | terminal x => exact ⟨dato x,h,rfl⟩
  | avanzar i U le sig ih =>
    rw [gana] at h
    have ok := h.frequently.mono ih
    obtain ⟨e,he⟩ := frequently_exists.mp ok
    exact ⟨e,Ultrafilter.frequently_iff_eventually.mp he⟩

/-- La cantidad de hijos en un pedido ordinario ya está fijada en este
punto. Es posible predecir la decoración de todos ellos conjuntamente. -/
theorem predecir_hijos {P : V → Prop} {J : Juego.{u,v} V} {s : Plan J}
    (h : gana P s) (l d : ℕ) (anota : V → Fin l → Fin d) :
    ∃ t : Fin l → Fin d, gana (fun v => P v ∧ anota v = t) s :=
  predecir anota h

section Ordinarias
variable {X : Type u} (U : Ultrafilter X) (π : Y → X)
     (M : Y → Ultrafilter X) (admisible : Y → Prop)

def acepta (D : Set X) (y : Y) : Prop :=
  admisible y ∧ π y ∈ D ∧ D ∈ M y

/-- Filtro de las elecciones ordinarias de grado constante, que puede
ser impropio si no existe una elección con la capacidad solicitada. -/
def respuestas : Filter Y where
  sets := {S | ∃ D ∈ U, ∀ y, acepta π M admisible D y → y ∈ S}
  univ_sets := ⟨univ,univ_mem,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro S A ⟨D,h,inc⟩ ha
    exact ⟨D,h,fun y e => ha (inc _ e)⟩
  inter_sets := by
    rintro S A ⟨D,h,inc⟩ ⟨E,k,sub⟩
    refine ⟨D ∩ E,inter_mem h k,?_⟩
    rintro y ⟨a,⟨p,q⟩,t⟩
    exact ⟨inc y ⟨a,p,mem_of_superset t inter_subset_left⟩,
      sub y ⟨a,q,mem_of_superset t inter_subset_right⟩⟩

theorem frecuente_ordinaria (P : Y → Prop) :
    (∃ᶠ y in respuestas U π M admisible, P y) ↔
       ∀ D ∈ U, ∃ y, acepta π M admisible D y ∧ P y := by
  rw [frequently_iff]
  constructor
  · intro h D hd
    exact h (U:={y | acepta π M admisible D y}) ⟨D,hd,fun _ e => e⟩
  · rintro h _ ⟨D,hd,i⟩
    obtain ⟨y,e,k⟩ := h D hd
    exact ⟨y,i y e,k⟩

theorem desfavorable_ordinaria {P : Y → Prop}
    (h : ¬∃ᶠ y in respuestas U π M admisible, P y) :
    ∃ D ∈ U, ∀ y, acepta π M admisible D y → ¬P y :=
  not_frequently.mp h

theorem responde_ordinaria {J : Ultrafilter Y}
    (h : J.toFilter ≤ respuestas U π M admisible) :
    (∀ᶠ y in J, admisible y) ∧ J.map π=U ∧ J.bind M=U := by
  refine ⟨h ⟨univ,univ_mem,fun _ e => e.1⟩,Ultrafilter.eq_of_le ?_,Ultrafilter.eq_of_le ?_⟩
  · intro S hs
    exact h (U:=π ⁻¹' S) ⟨S,hs,fun _ e => e.2.1⟩
  intro S hs
  exact h (U:={y | S ∈ M y}) ⟨S,hs,fun _ e => e.2.2⟩

end Ordinarias

end Particion592.Partidas

#print axioms Particion592.Partidas.favorable_iff
#print axioms Particion592.Partidas.predecir_hijos

#print axioms Particion592.Partidas.responde_ordinaria
