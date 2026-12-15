import Formas

/-!
# Ensayos sobre el valor total en el proceso auxiliar

Se puede exigir una propiedad de medida uno durante la ejecución del
proceso auxiliar, incluso si se conserva un número arbitrario de marcas.
-/
noncomputable section
open Set Filter Ordinal
namespace Particion592.Interaccion
open Proceso Proyecciones Tuplas

variable {A B M : Type} {μ : Ultrafilter A} {p : Proceso A}

theorem transmite_semilla (U : Ultrafilter ℕ) : (semilla U).transmite U := by
  intro P h
  rw [semilla,cumple]
  filter_upwards [h] with v hv
  rw [opcion,cumple]
  intro u;cases u <;> exact hv

theorem transmite_fila (t : p.transmite μ) (l : List Bool) :
    (fila μ p l).transmite (serie μ l.length) := by
  induction l with
  | nil => exact fun _ h => h
  | cons b l ih =>
    intro P h
    rw [List.length_cons,siguiente] at h
    rw [fila,anteponer,cumple_ligar]
    have e : (if b then p else mudo μ).transmite μ := by
      cases b
      · exact mudo_transmite _
      exact t
    apply e
    filter_upwards [h] with v hv
    rw [cumple_ligar]
    exact ih _ hv

theorem transmite_abrir (U : Ultrafilter ℕ) (t : p.transmite μ) :
    (abrir U μ p).transmite (padron U μ) := by
  intro P h
  rw [abrir,cumple]
  intro n
  rw [cumple]
  filter_upwards [maximo U (M:={m | ∀ᶠ l in serie μ (m+1), P l}) h (n+1)] with j hj
  obtain ⟨u,m,_,k,rfl⟩ := hj
  rw [distribuir_eq]
  apply transmite_fila t
  rw [plazas_largo]
  exact k

variable {Q : Type} {T : Arbol Q A} {n : ℕ}

theorem transmite_consumir (C : Cierre T B) (r : Ord) (x : Estado T μ n)
    (t : p.transmite μ) : (consumir C p r x).transmite (terminado C x) := by
  classical
  induction r using WellFoundedLT.induction generalizing x with
  | ind r ih =>
    rw [consumir]
    split
    · exact mudo_transmite _
    split
    · next e =>
      intro P h
      rw [cumple]
      intro u
      rw [cumple]
      filter_upwards [(servicio e (saldo_menor u)).resultado h] with y hy
      rw [cumple_ligar]
      apply t
      filter_upwards [hy] with v hv
      exact ih _ (saldo_menor u) _ P hv.2
    exact fun P _ => imposible_cumple P

namespace Aux
variable {W : Type 1} {E : Entorno W} {w : W}
  {K : A × M → Lista → W → Prop} {q : Aux A M} {P : A → Prop}

theorem agrega_valor (u : (olvida q).transmite μ) (e : ∀ᶠ v in μ, P v) (h : q.eval E K w) :
    q.eval E (fun v l t => P v.1 ∧ K v l t) w := by
  have g := u _ e
  rw [olvida,cumple_ligar] at g
  exact eval_test g h

theorem valor_frecuente (u : (olvida q).transmite μ)
    (h : q.eval E (fun v _ _ => P v.1) w) : ∀ᶠ v in μ, P v := by
  by_contra a
  have e : ∀ᶠ v in μ, ¬P v := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp a)
  obtain ⟨_,_,_,n,b⟩ := eval_alguno (agrega_valor u e h)
  exact n b

end Aux

end Particion592.Interaccion
#print axioms Particion592.Interaccion.transmite_consumir
#print axioms Particion592.Interaccion.Aux.agrega_valor
