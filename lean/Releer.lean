import Primeros

/-!
# Releer una etiqueta privada un número variable de veces

Si el próximo hijo no se anuncia como especial, la partida usa el
filtro de repetición. Una respuesta auxiliar satisfactoria se puede
proyectar a ese grado con las dos condiciones sobre D. El presupuesto
auxiliar decrece aunque la etiqueta y el grado de la vista no cambien.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Proyecciones

variable {Q A B M : Type} {μ : Ultrafilter A} {T : Arbol Q A}
  {p : Aux A (Option M)} {C : Cierre T B} {r t : Ord} {n j : ℕ}
  {x : Estado T μ n} {y : X T μ (n+1)} {H : Rama A} {L : Frente T μ B}
  {R : Adorno M} {S : Adorno (List M)}

def LeeFrente (C : Cierre T B) (p : Aux A (Option M)) (S : Adorno (List M))
    (L : Frente T μ B) :=
  ∀ ⦃n⦄ ⦃x : Estado T μ n⦄ ⦃r : Ord⦄, fondo x r → ∀ h : L.nivel≤n,
    Proyecta (Aux.cadena C p r x) S (L.corre x h)

theorem hijo_debajo (C : Cierre T B) {v : A}
    (d : (hijo y v).toFilter ≤ Filter.comap lugar (T.base (lugar y) v)) :
    debajo (hijo y v) (T.altura (lugar y)) :=
  (map_le_iff_le_comap.mpr d) (C.descenso (lugar y) v)

theorem Frente.rebasar (L : Frente T μ B) (x : Estado T μ n) (h : j≤n)
    (u : L.nivel≤j) : L.corre (medir x h) u = L.corre x (u.trans h) := by
  rw [Frente.corre,medir_dos]
  rfl

theorem bajar_hijo (u : j≤n) (g : X T μ (n+1) → X T μ (j+1))
    (ruta : Ruta T μ (volver T μ u) g) {v : A} (h : coherente y v) :
    hijo (g y) v = medir (hijo y v) u := (h _ _ _ ruta).symm

theorem bajar_altura (u : j≤n) (g : X T μ (n+1) → X T μ (j+1))
    (r : Ruta T μ (volver T μ u) g) (y : X T μ (n+1)) :
    T.altura (lugar (g y)) = T.altura (lugar y) := by
  obtain ⟨_,q⟩ := r.sucesora
  rw [q.localizacion]

theorem admite_ordinaria (u : j≤n) (g : X T μ (n+1) → X T μ (j+1))
    (ruta : Ruta T μ (volver T μ u) g)
    {D : Set (X T μ j)} {P : Set (X T μ n)} (sub : P ⊆ (volver T μ u) ⁻¹' D)
    (hp : proy y ∈ P) (h : cuida y ((n:Ord)+1+t) P) :
    Partidas.acepta proy media (fun z => (torre T μ j).fuerza z ((j:Ord)+1)) D (g y) := by
  have e : P ∈ media y := h.mono fun _ a => a.2.2.1
  obtain ⟨w,z,_,f⟩ := auxiliar_proyectada ruta hp h e sub
  refine ⟨?_,w,z⟩
  have le : (j:Ord)+1 ≤ (n:Ord)+1+t := by
    apply le_trans _ le_self_add
    rw [← Nat.cast_succ,← Nat.cast_succ]
    exact Nat.cast_le.mpr (Nat.succ_le_succ u)
  exact f.mono fun _ a => fuerte_menor a.2.2 le

theorem LeeFrente.repetir (z : LeeFrente C p S L) (h : L.nivel≤j)
    (a : (Aux.olvida p).transmite μ) (o : Proyecta p (Fijo none) (mudo μ))
    (d : Pocos R) (b : Proyecta p (Presente R) H.juego)
    (e : fondo x r) (u : j≤n) {m : Ord} (deb : debajo x m) :
    Proyecta (Aux.cadena C p r x) (Repite R S) (L.repetir h H m (medir x u)) := by
  induction r using WellFoundedLT.induction generalizing x m with
  | ind r ih =>
    intro W E K w aux
    have sep := Interpreta.mono aux (fun _ _ d => Repite.separa d)
    rw [Frente.repetir,eval]
    rcases sep.partir with sal|mas
    · refine ⟨false,?_⟩
      simp only [Bool.false_eq_true,↓reduceIte,Frente.rebasar]
      exact z e _ E K w sal
    refine ⟨true,?_⟩
    simp only [↓reduceIte,eval,repeticion]
    apply (Partidas.frecuente_ordinaria _ _ _ _ _).mpr
    intro D hD
    obtain ⟨g,ruta⟩ := ruta T μ u
    obtain ⟨t,lt,y,hp,k,l⟩ := primero_aceptado o d e mas
      (inter_mem (Ultrafilter.mem_map.mp hD) deb)
    refine ⟨g y,admite_ordinaria u g ruta inter_subset_left hp k,?_⟩
    rw [bajar_altura u g ruta,ite_eq_left (show T.altura (lugar y)<m from hp.2)]
    apply retiene.proyectar a b _ l
    filter_upwards [k] with v hv
    rw [bajar_hijo u g ruta hv.1]
    exact ih _ lt hv.2.1 (hijo_debajo C hv.2.2.2)

end Particion592.Interaccion
#print axioms Particion592.Interaccion.LeeFrente.repetir
