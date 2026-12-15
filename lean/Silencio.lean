import Selecciones

/-!
# Suprimir todas las marcas de una tarea

Cuando no se conserva ningún hijo, la operación completa se lee como
una sola consulta a su ley de referencia.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Tuplas Proyecciones

variable {A B M G : Type} {μ : Ultrafilter A} {U : Ultrafilter ℕ}
  {p : Aux A (Option M)} {D : G → Adorno M} {F : G → Rama A}
  {W : Type 1} {E : Entorno W} {w : W} {K : List A → Lista → W → Prop}

theorem mudas (n k : ℕ) (l : List ℕ)
    (e : (hilera (llenar μ n k l [])).eval E K w) : ∀ᶠ v in serie μ n, K v [] w := by
  induction n generalizing k K with
  | zero => rw [serie];exact e
  | succ n ih =>
    have eq : llenar μ (n+1) k l [] = blanca μ :: llenar μ n (k+1) l [] := by
      cases l <;> rfl
    rw [eq,hilera,eval_ligar] at e
    have t := eval_mudo.mp e
    rw [siguiente]
    filter_upwards [t] with v hv
    rw [eval_ligar] at hv
    have q := ih (k+1) hv
    exact q

theorem Traduce.omite_natural [Finite G] (g : Traduce μ p D F) (lib : U.toFilter ≤ atTop) :
    Proyecta (Aux.natural U μ p) (Fijo none) (mudo (padron U μ)) := by
  intro W E K w h
  have q := Proyecta.restringir (g.naturales lib {[]}) (R':=Fijo none) (by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨[],rfl,rfl,rfl⟩) E K w h
  obtain ⟨⟨l,z⟩,t⟩ := q
  rw [mem_singleton_iff] at z
  subst l
  change (ordinaria U μ []).eval E K w at t
  rw [ordinaria,eval] at t
  have f := Ultrafilter.frequently_iff_eventually.mp t
  rw [eval_mudo]
  change ∀ᶠ m in U, ∀ᶠ v in serie μ (m+1), K v [] w
  rw [siguiente] at f
  filter_upwards [f] with m hm
  rw [List.length_nil,serie] at hm
  change (montar μ [] [m]).eval E K w at hm
  rw [show [m]=[]++[m] by rfl,montar_eq] at hm
  exact mudas _ _ _ hm

theorem omite_grande {Q : Type} {T : Arbol Q A} {n : ℕ} {x : Estado T μ n}
    {r : Ord} (C : Cierre T B) (o : Proyecta p (Fijo none) (mudo μ)) (e : fondo x r) :
    Proyecta (Aux.grande C p r x) (Fijo none) (mudo (terminado C x)) := by
  intro W E K w h
  apply lista_omitida C o e
  refine Interpreta.mono (Interpreta.consigna h) ?_
  rintro l _ ⟨eq,rfl⟩
  have z := congrArg desplegar eq
  rw [vuelve] at z
  exact ⟨z,rfl⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Traduce.omite_natural
#print axioms Particion592.Interaccion.omite_grande
