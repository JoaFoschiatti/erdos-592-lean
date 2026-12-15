import Cobertura
import OrdenTotal

/-!
# Clasificación al dar la cobertura de palabras

La parte de tres términos usa una única premisa de combinatoria finita.
La equivalencia general usa además las dos relaciones positivas
publicadas por Schipperus. No necesita el paso local de la formulación
intermedia de TresTerminos.
-/
noncomputable section
open Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Modelos
open Interaccion.Arboles

/-- Enunciado de la cobertura independiente de cualquier formato de
archivo o de la herramienta que haya producido los certificados. -/
def Perfiles (D : ℕ) : Prop :=
  ∀ w : List ℕ, (∀ k ∈ w, 1 ≤ k ∧ k ≤ 3) → w.length % 2 = 1 →
    ∃ p : Reflejo.Perfil, p.valido ∧ p.numero ≤ D+3 ∧
      (Reflejo.tres p w ∨ Reflejo.tres p w.reverse)

theorem de_perfiles {D : ℕ} (h : Perfiles D) : Cobertura D := by
  intro w a b
  obtain ⟨p,t,u,g⟩ := h w a b
  left
  rcases g with v|v
  · exact ⟨(p,false),t,u,v⟩
  exact ⟨(p,true),t,u,v⟩

theorem a_perfiles {D : ℕ} (h : Cobertura D) : Perfiles D := by
  intro w a b
  obtain ⟨⟨p,g⟩,t,u,v⟩ := (h w a b).perfil
  refine ⟨p,t,u,?_⟩
  cases g
  · exact .inl v
  exact .inr v

private theorem abrir_permitido {ξ : Ord} (num : (ω^ξ).card ≤ ℵ₀) (h : permitido ξ) :
    Nonempty (Operacion (ω^ξ)) := by
  apply operacion num
  rcases h with rfl|e
  · exact .inl (opow_zero _)
  exact .inr (congrArg (fun u => ω^u) e)

theorem tres_por_perfiles {D : ℕ} (cub : Perfiles D) (d : 3≤D)
    {ξ η ζ : Ord} (x : η ≤ ξ) (y : ζ ≤ η)
    (num : (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀) :
    Particion (ω^(ω^(ω^ξ+ω^η+ω^ζ))) ↔ permitido ξ ∧ permitido η ∧ permitido ζ := by
  refine ⟨permitidos x y num,?_⟩
  rintro ⟨u,v,w⟩
  have g := (Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num
  have t : (ω^ξ + ω^η).card ≤ ℵ₀ :=
    (Ordinal.card_le_card le_self_add).trans g
  obtain ⟨p⟩ := abrir_permitido ((Ordinal.card_le_card le_self_add).trans t) u
  obtain ⟨q⟩ := abrir_permitido ((Ordinal.card_le_card le_add_self).trans t) v
  obtain ⟨r⟩ := abrir_permitido ((Ordinal.card_le_card le_add_self).trans g) w
  exact (de_perfiles cub).tres_operaciones d p q r g

theorem clasificacion_por_perfiles {D : ℕ} (clasico : HastaDos) (cub : Perfiles D) (d : 3≤D)
    (β : Ord) (num : β.card ≤ ℵ₀) : Particion (ω^β) ↔ Rangos.Candidato β := by
  constructor
  · intro h
    by_contra no
    exact (Rangos.negativo_global num no).negacion h
  rintro (rfl|rfl|⟨γ,rfl,h⟩)
  · exact Pequenos.cero
  · exact Pequenos.dos
  rcases h with rfl|⟨ξ,rfl⟩|⟨ξ,η,p,rfl⟩|⟨ξ,η,ζ,p,q,rfl,u,v,w⟩
  · rw [opow_zero]
    exact Pequenos.uno
  · exact clasico.1 ξ num
  · exact clasico.2 ξ η p num
  exact (tres_por_perfiles cub d p q num).mpr ⟨u,v,w⟩

theorem ordenes_por_perfiles {D : ℕ} (clasico : HastaDos) (cub : Perfiles D) (d : 3≤D)
    (α : Ord) (num : α.card ≤ ℵ₀) : Particion α ↔ Rangos.OrdenCandidato α := by
  constructor
  · intro h
    by_contra no
    exact (Rangos.necesario_orden num no).negacion h
  rintro (rfl|⟨β,rfl,q⟩)
  · intro R B _
    exact .inl ⟨∅,by simp,by simp⟩
  exact (clasificacion_por_perfiles clasico cub d _
    ((Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num)).mpr q

theorem primer_interior {D : ℕ} (cub : Perfiles D) (d : 3≤D) :
    Particion (ω^(ω^(3:Ord))) := by
  have eq : (1:Ord)+1+1=3 := by
    exact_mod_cast (show (1:ℕ)+1+1=3 by rfl)
  have num : ((1:Ord)+1+1).card ≤ ℵ₀ := by
    rw [eq]
    exact (Ordinal.card_le_card (natCast_lt_omega0 3).le).trans card_omega0.le
  have t := (de_perfiles cub).tres_operaciones d .uno .uno .uno num
  rwa [eq] at t

end Particion592.Modelos
#print Particion592.Modelos.Perfiles
#print axioms Particion592.Modelos.primer_interior
#print axioms Particion592.Modelos.tres_por_perfiles
#print axioms Particion592.Modelos.clasificacion_por_perfiles
#print axioms Particion592.Modelos.ordenes_por_perfiles
