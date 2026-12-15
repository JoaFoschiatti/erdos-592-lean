import Tareas

/-!
# La hipótesis local que basta para construir una copia roja

Aquí solo se supone que el procedimiento sobre los registros finitos
puede atender una petición admisible de paso hasta la próxima hoja.
La prueba de la admisibilidad usando los ultrafiltros y las partidas
forma parte del argumento escrito. No se supone que exista una familia
infinita de prefijos ni una copia de orden preasignado.
-/

noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w u v

structure Programa (P : Type u) (V : Type v) (r rojo : V → V → Prop) where
  raiz : P
  pendientes : P → List Tarea.{w}
  primero : P → ℕ
  dominio : P → Set V
  prolonga : P → P → Prop
  respeta : ∀ p q, prolonga p q → Tarea.Paso (pendientes p) (pendientes q)
  legal : List P → Prop
  inicial : legal [raiz]
  contiene : ∀ p q, prolonga p q → dominio q ⊆ dominio p
  orden : ∀ p q t, prolonga p q → prolonga p t →
    primero q < primero t → Antes r (dominio q) (dominio t)
  etapa : ∀ L, legal L → ∀ p ∈ L, ∀ l, Tarea.Paso (pendientes p) l → ∀ n : ℕ,
      ∃ q, legal (q :: L) ∧ prolonga p q ∧ l = pendientes q ∧ n < primero q
  completo : ∀ L, legal L → ∀ p ∈ L, Tarea.suma (pendientes p) = 0 → (dominio p).Nonempty
  homogeneo : ∀ L, legal L → ∀ p ∈ L, Tarea.suma (pendientes p) = 0 →
      ∀ q ∈ L, Tarea.suma (pendientes q) = 0 →
      ∀ x ∈ dominio p, ∀ y ∈ dominio q, r x y → rojo x y

namespace Programa
variable {P : Type u} {V : Type v} {r C : V → V → Prop}

def familia (F : Programa.{w,u,v} P V r C) : Familia.{w,u,v} P V r C where
  raiz := F.raiz
  grado := Tarea.suma ∘ F.pendientes
  fecha := F.primero
  dominio := F.dominio
  hijo := F.prolonga
  legal := F.legal
  inicial := F.inicial
  baja p q h := (F.respeta p q h).disminuye
  contiene := F.contiene
  orden := F.orden
  ampliar := by
    intro L c p hp b h n
    obtain ⟨l,paso,le⟩ := Tarea.disponibles h
    obtain ⟨q,i,k,rfl,z⟩ := F.etapa L c p hp l paso n
    exact ⟨q,i,k,le,z⟩
  completo := F.completo
  homogeneo := F.homogeneo

theorem tres_operaciones {X : Type w} [LinearOrder X] [WellFoundedLT X]
    {rojo : X → X → Prop} {a b c : Ordinal.{w}}
    (F : Programa.{w,u,w} P X (· < ·) rojo)
    (h : F.pendientes F.raiz = Tarea.trabajo a b c)
    (ha : a=1 ∨ ω^a=a) (hb : b=1 ∨ ω^b=b) (hc : c=1 ∨ ω^c=c)
    (num : ∃ e : ℕ → Ordinal.{w}, ∀ i < ω^(a+b+c), ∃ n, e n = i) :
    ∃ S : Set X, S ⊆ F.dominio F.raiz ∧ Copia (· < ·) S (ω^(ω^(a+b+c))) ∧
        ∀ x ∈ S, ∀ y ∈ S, x < y → rojo x y := by
  have g : F.familia.grado F.familia.raiz = ω^(a+b+c) := by
    change Tarea.suma (F.pendientes F.raiz) = _
    rw [h,Tarea.trabajo_suma ha hb hc]
  obtain ⟨e,enumera⟩ := num
  have hn : ∀ i < F.familia.grado F.familia.raiz, ∃ n, e n=i := by rwa [g]
  have resultado := F.familia.copia_roja e hn
  rw [g] at resultado
  exact resultado

end Programa
end Particion592.Rangos
#check Particion592.Rangos.Programa.tres_operaciones
#print axioms Particion592.Rangos.Programa.tres_operaciones
