import Guia
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# De la cobertura por perfiles al intercambio de las tres historias

Se codifican únicamente el tipo de cada bloque y el estado al salir.
El conjunto de historias puede ser infinito. La imagen de la función
que asigna a cada palabra la guía de un testigo es finita.
-/
noncomputable section

namespace Particion592.Prefijos
open Reflejo Certificados

private def eventoF (e : Evento) := (e.actor,e.finaliza,e.cede)
private def estadoF (s : Estado) := (s.vivo,s.turno)
private def claseF : Clase → Actor ⊕ Evento
  | .libre i => .inl i
  | .fija e => .inr e

instance : Finite Evento := Finite.of_injective eventoF (by
  intro e f
  cases e;cases f;simp [eventoF])
instance : Finite Estado := Finite.of_injective estadoF (by
  intro e f
  cases e;cases f;simp [estadoF])
local instance : Fintype Evento := Fintype.ofFinite _
local instance : Fintype Estado := Fintype.ofFinite _

instance : Finite Clase := Finite.of_injective claseF (by
  intro e f
  cases e <;> cases f <;> simp [claseF])

local instance : Fintype Clase := Fintype.ofFinite _

abbrev Registro (D : ℕ) := {l : List Clave // l.length ≤ 2*D+7}

private def codificar {D : ℕ} (x : Registro D) : Fin (2*D+7) → Option Clave :=
  fun i => x.val[i.val]?

instance (D : ℕ) : Finite (Registro D) := by
  apply Finite.of_injective (codificar (D:=D))
  intro x y h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases q : i < 2*D+7
  · exact congrFun h ⟨i,q⟩
  rw [List.getElem?_eq_none (x.property.trans (le_of_not_gt q)),
      List.getElem?_eq_none (y.property.trans (le_of_not_gt q))]

def Modelo (w : Pal) (t : Partes) :=
  total inicial (concatenar t) ∧
  ∃ s, vista 0 1 w s ∧ vista 0 2 w s ∧ vista 1 2 w s ∧ concatenar t=anotar s

theorem de_cobertura {W : Type} (w : W → Pal) (D : ℕ)
    (impar : ∀ i, (w i).length%2=1) (h : ∀ i, Cubierta D (w i)) :
    ∃ (f : W → Registro D) (t : W → Partes),
      (∀ i, Modelo (w i) (t i) ∧ (f i).val=guia inicial (t i)) ∧
      ∀ i j k, f i=f j → f i=f k →
        ∃ r, total inicial (concatenar r) ∧ guia inicial r=(f i).val ∧
          proyeccion 0 r=proyeccion 0 (t i) ∧ proyeccion 1 r=proyeccion 1 (t j) ∧
          proyeccion 2 r=proyeccion 2 (t k) := by
  classical
  have existe (i : W) : ∃ t, Modelo (w i) t ∧ t.length ≤ 2*D+7 := by
    obtain ⟨_,a⟩ := (h i).perfil
    obtain ⟨s,t,x,y,z,u,v,k⟩ :=
      por_bloques (fusion (impar i) (impar i) (impar i) a a a)
    exact ⟨t,⟨by rw [v];exact u,s,x,y,z,v⟩,k⟩
  choose t ht le using existe
  let f := fun i => (⟨guia inicial (t i),by rw [longitud_guia];exact le i⟩ : Registro D)
  refine ⟨f,t,fun i => ⟨ht i,rfl⟩,?_⟩
  intro i j k p q
  exact mezclar_historias (ht i).1 (ht j).1 (ht k).1
    (congrArg Subtype.val p) (congrArg Subtype.val q)

end Particion592.Prefijos
#check Particion592.Prefijos.de_cobertura
#print axioms Particion592.Prefijos.de_cobertura
