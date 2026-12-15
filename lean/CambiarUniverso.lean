import Universos

/-!
# La clasificación en cualquier universo de Lean

La entrada es una igualdad booleana correspondiente a un cálculo
finito. Ya no hay hipótesis sobre otros teoremas de partición.
-/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Universos
universe u
open Interaccion.Espina (hasta_dos)
open Verificador

def Flecha (a : Ordinal.{u}) : Prop :=
  ∀ R B : SimpleGraph a.ToType, IsCompl R B →
    (∃ S : Set a.ToType, R.IsClique S ∧ typeLT S=a) ∨
    ∃ S : Set a.ToType, B.IsClique S ∧ #S=3

variable {a : O}
abbrev Orden (X : Type u) [LT X] := fun a b : X => a < b

theorem equivalencia (a : O) :
    Nonempty (Orden a.ToType ≃r Orden (subir.{u} a).ToType) := by
  apply Ordinal.lift_type_eq.{0,u,0}.mp
  change subir (typeLT a.ToType) = Ordinal.lift.{0} (typeLT (subir.{u} a).ToType)
  rw [type_toType,type_toType,Ordinal.lift_id']

theorem eleva (h : Modelos.Particion a) : Flecha (subir.{u} a) := by
  intro R B c
  obtain ⟨f⟩ := equivalencia.{u} a
  have t : IsCompl (R.comap f) (B.comap f) := by
    rw [← c.compl_eq]
    have e : Rᶜ.comap f = (R.comap f)ᶜ := by
      ext x y
      rw [SimpleGraph.comap_adj,SimpleGraph.compl_adj,SimpleGraph.compl_adj,SimpleGraph.comap_adj]
      exact and_congr_left' (not_congr f.injective.eq_iff)
    rw [e]
    exact isCompl_compl
  have tr {G : SimpleGraph (subir.{u} a).ToType} {S : Set a.ToType}
      (e : (G.comap f).IsClique S) : G.IsClique (f '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact e hx hy (fun r => ne (congrArg f r))
  rcases h _ _ t with ⟨S,q,o⟩|⟨S,q,k⟩
  · refine .inl ⟨f '' S,tr q,?_⟩
    let g : Orden S ≃r Orden (f '' S) :=
      ⟨Equiv.Set.image f S f.injective,by intro x y;exact f.map_rel_iff⟩
    have e := g.ordinal_lift_type_eq
    change subir (typeLT S) = Ordinal.lift.{0} (typeLT (f '' S)) at e
    rw [Ordinal.lift_id',o] at e
    exact e.symm
  refine .inr ⟨f '' S,tr q,?_⟩
  have e := Cardinal.lift_mk_eq'.mpr ⟨Equiv.Set.image f S f.injective⟩
  rw [k,Cardinal.lift_ofNat,Cardinal.lift_id'] at e
  exact e.symm

theorem de_potencia {β : Ordinal.{u}} {D : ℕ} (cub : Modelos.Perfiles D) (le : 3≤D)
    (num : β.card ≤ ℵ₀) : Flecha (ω^β) ↔ Rangos.Candidato β := by
  constructor
  · intro e
    by_contra no
    exact (Rangos.negativo_global num no).negacion e
  intro h
  obtain ⟨v,rfl⟩ := baja num
  have m : v.card ≤ ℵ₀ := (Cardinal.lift_le_aleph0.{0,u} (c:=v.card)).mp (by rwa [Ordinal.lift_card])
  rw [← potencia]
  exact eleva ((Modelos.clasificacion_por_perfiles hasta_dos cub le v m).mpr (bajar_candidato h))

theorem de_ordinal {α : Ordinal.{u}} {D : ℕ} (cub : Modelos.Perfiles D) (le : 3≤D)
    (num : α.card ≤ ℵ₀) : Flecha α ↔ Rangos.OrdenCandidato α := by
  constructor
  · intro h
    by_contra no
    exact (Rangos.necesario_orden num no).negacion h
  rintro (rfl|⟨β,rfl,h⟩)
  · intro R B _
    exact .inl ⟨∅,by simp,by simp⟩
  exact (de_potencia cub le ((Ordinal.card_le_card
    (right_le_opow _ one_lt_omega0)).trans num)).mpr h

theorem desde_datos {d p f : String} (e : comprobar 15 d p f=true)
    (β : Ordinal.{u}) (num : β.card ≤ ℵ₀) :
    Flecha (ω^β) ↔ Rangos.Candidato β :=
  de_potencia (Modelos.perfiles_comprobados e) (by decide) num

theorem ordinal_desde_datos {d p f : String} (e : comprobar 15 d p f=true)
    (α : Ordinal.{u}) (num : α.card ≤ ℵ₀) :
    Flecha α ↔ Rangos.OrdenCandidato α :=
  de_ordinal (Modelos.perfiles_comprobados e) (by decide) num

end Particion592.Universos
#check Particion592.Universos.desde_datos
#print axioms Particion592.Universos.desde_datos
#print axioms Particion592.Universos.ordinal_desde_datos
