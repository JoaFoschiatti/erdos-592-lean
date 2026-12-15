import Comprobar
import ReduccionFinal

/-!
# De la salida afirmativa del verificador a la clasificación

La premisa computacional es la igualdad a «true» de una función pura
sobre datos finitos. No se usa ningún axioma de evaluación nativa en
este módulo. La única otra premisa en la clasificación global es el
resultado clásico de uno y dos términos.
-/
noncomputable section
open Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Modelos
open Verificador

variable {d p f : String} {D : ℕ}

theorem perfiles_comprobados (e : comprobar D d p f=true) : Perfiles D :=
  comprobar_bien e

theorem tres_comprobados (e : comprobar 15 d p f=true) {ξ η ζ : Ord}
    (u : η≤ξ) (v : ζ≤η) (num : (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀) :
    Particion (ω^(ω^(ω^ξ+ω^η+ω^ζ))) ↔ permitido ξ ∧ permitido η ∧ permitido ζ :=
  tres_por_perfiles (perfiles_comprobados e) (by decide) u v num

theorem clasificacion_comprobada (clasico : HastaDos) (e : comprobar 15 d p f=true)
    (β : Ord) (num : β.card ≤ ℵ₀) : Particion (ω^β) ↔ Rangos.Candidato β :=
  clasificacion_por_perfiles clasico (perfiles_comprobados e) (by decide) β num

theorem ordinal_comprobado (clasico : HastaDos) (e : comprobar 15 d p f=true)
    (α : Ord) (num : α.card ≤ ℵ₀) : Particion α ↔ Rangos.OrdenCandidato α :=
  ordenes_por_perfiles clasico (perfiles_comprobados e) (by decide) α num

end Particion592.Modelos
#print axioms Particion592.Modelos.perfiles_comprobados
#check Particion592.Modelos.tres_comprobados
#print axioms Particion592.Modelos.tres_comprobados
#check Particion592.Modelos.clasificacion_comprobada
#print axioms Particion592.Modelos.clasificacion_comprobada
