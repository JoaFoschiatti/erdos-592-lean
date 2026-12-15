import CortesDos
import ReduccionFinal

/-!
# Los ordinales de uno y dos sumandos indecomponibles

Se obtiene en Lean una demostración independiente de la relación
positiva publicada por Schipperus. No usa la cobertura ternaria ni
ninguna comprobación de archivos.
-/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Interaccion.Espina

variable {A B : Base} {a b : Ord}

theorem dos_capas (L : Completo ordenar A peso a) (R : Completo A B tam b)
    (c : Escala (a+b) B) (num : (a+b).card ≤ ℵ₀) :
    Modelos.Particion (ω^(ω^(a+b))) := by
  obtain ⟨s,h⟩ := c
  let E : Modelos.Espacio (a+b) := {
    V := B.V
    r := B.r
    total := B.total
    escala := s
    referencia := B.U
    umbral := by rw [h];exact B.libre.1 }
  let p := Aux.olvida (raiz L R)
  have f : SirveEn E p := by
    change Aporta B.U B.r s.nombre _ _ ∧ Libre B.U B.r s.nombre
    rw [h]
    exact ⟨alto_raiz _ _,B.libre⟩
  exact por_proceso f (no_azul cinco_bastan L R) num

theorem una_capa (L : Completo ordenar A peso a)
    (c : Escala a A) (num : a.card ≤ ℵ₀) : Modelos.Particion (ω^(ω^a)) := by
  have g : Escala (a+0) A := by rwa [add_zero]
  have t := dos_capas L (cero A tam) g (by rwa [add_zero])
  rwa [add_zero] at t

theorem primera_torre {ξ : Ord} (q : (ω^ξ).card ≤ ℵ₀) :
    ∃ A, Nonempty (Completo ordenar A peso (ω^ξ)) ∧ Escala (ω^ξ) A := by
  obtain ⟨A,c,d⟩ := aumento (A:=ordenar) (a:=0) Modelos.natural peso q
  exact ⟨A,⟨d⟩,by rwa [zero_add] at c⟩

theorem uno_publicado (ξ : Ord) (h : (ω^(ω^ξ)).card ≤ ℵ₀) :
    Modelos.Particion (ω^(ω^(ω^ξ))) := by
  have t := (Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans h
  obtain ⟨A,⟨L⟩,c⟩ := primera_torre t
  exact una_capa L c t

theorem dos_publicado (ξ η : Ord) (h : (ω^(ω^ξ+ω^η)).card ≤ ℵ₀) :
    Modelos.Particion (ω^(ω^(ω^ξ+ω^η))) := by
  have t := (Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans h
  obtain ⟨A,⟨L⟩,c⟩ := primera_torre ((Ordinal.card_le_card le_self_add).trans t)
  obtain ⟨B,m,R⟩ := aumento (matriz c) tam ((Ordinal.card_le_card le_add_self).trans t)
  exact dos_capas L R m t

theorem hasta_dos : Modelos.HastaDos :=
  ⟨uno_publicado,fun ξ η _ => dos_publicado ξ η⟩

end Particion592.Interaccion.Espina
#check Particion592.Interaccion.Espina.hasta_dos
#print axioms Particion592.Interaccion.Espina.hasta_dos
#print axioms Particion592.Interaccion.Espina.dos_publicado
