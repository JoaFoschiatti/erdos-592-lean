import Releer

/-!
# Proyección de una selección auxiliar en las listas épsilon

La primera aparición de cada etiqueta necesita una entrada especial.
En una etiqueta compartida se pasa inmediatamente a la siguiente.
En las privadas se permite decidir tras cada hijo si se desea otro.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Proyecciones

variable {Q A B M : Type} {μ : Ultrafilter A} {T : Arbol Q A}
  {p : Aux A (Option M)} {C : Cierre T B} {r t : Ord} {n j : ℕ}
  {x : Estado T μ n} {y : X T μ (n+1)} {H : Rama A} {L : Frente T μ B}
  {R : Adorno M} {S : Adorno (List M)}

theorem medir_hijo (u : j+1≤n) {v : A} (h : coherente y v) :
    hijo (volver T μ u (proy y)) v = medir (hijo y v) (Nat.le_of_succ_le u) := by
  obtain ⟨g,t⟩ := ruta T μ (Nat.le_of_succ_le u)
  obtain ⟨_,z⟩ := t.sucesora
  obtain ⟨_,l⟩ := ruta T μ u
  have eq : g=(volver T μ u ∘ proy) := (z.unica (.paso l)).1
  rw [← bajar_hijo _ g t h,eq]
  rfl

theorem medir_altura (u : j+1≤n) (y : X T μ (n+1)) :
    T.altura (lugar (volver T μ u (proy y))) = T.altura (lugar y) := by
  obtain ⟨_,t⟩ := ruta T μ u
  rw [t.localizacion]
  rfl

/-- Tratamiento común de la primera selección de una etiqueta. -/
theorem proy_especial (a : (Aux.olvida p).transmite μ) (o : Proyecta p (Fijo none) (mudo μ))
    (d : Pocos R) (b : Proyecta p (Presente R) H.juego)
    (e : fondo x r) (u : j+1≤n) (f : X T μ (j+1) → A → Proceso B)
    (s : ∀ {t : Ord} {y : X T μ (n+1)} {v : A}, coherente y v → fondo (hijo y v) t →
      debajo (hijo y v) (T.altura (lugar y)) →
      Proyecta (Aux.cadena C p t (hijo y v)) S (f (volver T μ u (proy y)) v)) :
    Proyecta (Aux.cadena C p r x) (Agrega R S)
      (consulta (medir x u) (fun z => H.juego.ligar (f z))) := by
  intro W E K w h
  rw [eval,frequently_iff]
  intro D g
  obtain ⟨t,_,y,z,keep,ret⟩ := primero_aceptado o d e h (Ultrafilter.mem_map.mp g)
  refine ⟨_,z,retiene.proyectar a b ?_ ret⟩
  filter_upwards [keep] with v hv
  exact s hv.1 hv.2.1 (hijo_debajo C hv.2.2.2)

theorem LeeFrente.comun (z : LeeFrente C p S L) (h : L.nivel≤j)
    (a : (Aux.olvida p).transmite μ) (o : Proyecta p (Fijo none) (mudo μ))
    (d : Pocos R) (b : Proyecta p (Presente R) H.juego) :
    LeeFrente C p (Agrega R S) (L.compartido h H) := by
  intro n x r e u
  change j+1≤n at u
  apply proy_especial a o d b e u (fun y v => L.corre (hijo y v) h)
  intro t y v cohe f _
  rw [medir_hijo _ cohe,Frente.rebasar]
  exact z f _

theorem LeeFrente.privada (z : LeeFrente C p S L) (h : L.nivel≤j)
    (a : (Aux.olvida p).transmite μ) (o : Proyecta p (Fijo none) (mudo μ))
    (d : Pocos R) (b : Proyecta p (Presente R) H.juego) :
    LeeFrente C p (Agrega R (Repite R S)) (L.privado h H) := by
  intro n x r e u
  change j+1≤n at u
  apply proy_especial a o d b e u
    (fun y v => L.repetir h H (T.altura (lugar y)) (hijo y v))
  intro t y v cohe f g
  rw [medir_hijo _ cohe,medir_altura]
  exact z.repetir h a o d b f _ g

theorem lista_omitida (C : Cierre T B) (o : Proyecta p (Fijo none) (mudo μ))
    (e : fondo x r) : Proyecta (Aux.cadena C p r x) (Fijo []) (mudo (terminado C x)) := by
  induction r using WellFoundedLT.induction generalizing x with
  | ind r ih =>
    rcases eq_or_ne r 0 with h|h
    · subst r
      rw [Aux.cadena,ite_eq_left rfl]
      exact Proyecta.blanco _ _
    intro W E K w u
    rw [Aux.cadena_pos _ _ _ _ (pos_iff_ne_zero.mpr h) e,eval] at u
    obtain ⟨i,z⟩ := u
    rw [eval] at z
    have g := servicio e (saldo_menor i)
    rw [eval_mudo,terminado,← g.despues]
    change ∀ᶠ y : X T μ (n+1) in recurso e (saldo_menor i),
      ∀ᶠ v : A in μ, ∀ᶠ b in terminado C (hijo y v), K b [] w
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp z,g.sigue] with y hy good
    have z : ∀ᶠ v : A in μ, Interpreta (Aux.cadena C p (saldo i) (hijo y v))
        E (Fijo []) K w := by
      refine eval_mudo.mp (o E (fun v _ t => Interpreta (Aux.cadena C p (saldo i) (hijo y v))
        E (Fijo []) K t) w ?_)
      have hy' : Interpreta (Aux.unir p
          (fun v => Aux.cadena C p (saldo i) (hijo y v)) (fun _ z => z) saltar) E
          (Fijo []) K w := hy
      refine eval_mono ?_ hy'.unir
      rintro ⟨v,m⟩ _ t k
      cases m with
      | none => exact ⟨[],⟨rfl,rfl⟩,k⟩
      | some m =>
        obtain ⟨_,_,_,_,⟨eq,_⟩,_⟩ := eval_alguno k
        contradiction
    filter_upwards [z,good] with v hv goodv
    exact eval_mudo.mp (ih _ (saldo_menor i) goodv.2.1 _ _ _ hv)

theorem lee_fin (C : Cierre T B) (o : Proyecta p (Fijo none) (mudo μ)) :
    LeeFrente C p (Fijo []) (Frente.fin C μ) := by
  intro n x r e h W E K w z
  have v := eval_mudo.mp (lista_omitida C o e E K w z)
  rw [← termino_cambia C x h] at v
  rw [Frente.corre,eval]
  exact Ultrafilter.frequently_iff_eventually.mpr v

end Particion592.Interaccion
#print axioms Particion592.Interaccion.LeeFrente.comun
#print axioms Particion592.Interaccion.LeeFrente.privada
#print axioms Particion592.Interaccion.lee_fin
