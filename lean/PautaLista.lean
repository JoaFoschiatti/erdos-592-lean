import Sintaxis

/-!
# Compilar una descripción finita en un frente de lista

La altura de la casilla se cuenta desde la derecha, de modo que cada
nueva entrada especial deja las casillas restantes disponibles.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Proyecciones Reflejo

variable {Q A B G M : Type} {μ : Ultrafilter A} {T : Arbol Q A}
    {p : Aux A (Option M)} {c : Cierre T B} {D : G → Adorno M}
    {Z : G → Banda} {C : Compatible G} {F : G → Rama A}
    {l t : List (Casilla G)} {i a b : Actor} {r : Ord} {n : ℕ}

def frente (c : Cierre T B) (μ : Ultrafilter A) (F : G → Rama A) :
    (l : List (Casilla G)) → {L : Frente T μ B // L.nivel≤l.length}
  | [] => ⟨Frente.fin c μ,le_refl 0⟩
  | none::l =>
    let L := frente c μ F l
    ⟨L.val,Nat.le_succ_of_le L.property⟩
  | some (false,g)::l =>
    let L := frente c μ F l
    ⟨L.val.compartido L.property (F g),le_refl _⟩
  | some (true,g)::l =>
    let L := frente c μ F l
    ⟨L.val.privado L.property (F g),le_refl _⟩

theorem Realiza.frente_valido (z : Realiza μ p D Z C F) (c : Cierre T B)
    (l : List (Casilla G)) : Frente.Valido c (frente c μ F l).val := by
  induction l with
  | nil => exact Frente.fin_valido _ _
  | cons k l ih =>
    cases k with
    | none => exact ih
    | some k =>
      obtain ⟨v,g⟩ := k
      cases v
      · exact ih.compartido (frente c μ F l).property (z.buena _)
      exact ih.privado (frente c μ F l).property (z.buena _)

theorem Realiza.frente_zona (z : Realiza μ p D Z C F) (c : Cierre T B)
    (l : List (Casilla G)) : (frente c μ F l).val.zona=region Z l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    cases k with
    | none => exact ih
    | some k =>
      obtain ⟨v,g⟩ := k
      cases v <;> change (F g).zona ∪ (frente c μ F l).val.zona = Z g ∪ region Z l <;>
        rw [ih,z.sitio]

theorem Traduce.frente_lee (z : Traduce μ p D F) (c : Cierre T B) (l : List (Casilla G)) :
    LeeFrente c p (lee D l) (frente c μ F l).val := by
  induction l with
  | nil => rw [base_lee];exact lee_fin _ z.vacia
  | cons u l ih =>
    cases u with
    | none => exact ih
    | some u =>
      obtain ⟨v,g⟩ := u
      cases v
      · rw [← show sola g=some (false,g) from rfl,lee_sola]
        exact ih.comun (frente c μ F l).property z.transmite z.vacia
          (z.finita _) (z.etiqueta _)
      rw [← show varias g=some (true,g) from rfl,lee_varias]
      exact ih.privada (frente c μ F l).property z.transmite z.vacia
        (z.finita _) (z.etiqueta _)

theorem Realiza.frente_junta (z : Realiza μ p D Z C F) (c : Cierre T B)
    (h : Juntas Z C i a b l t) :
    Frente.Pareja i a b c (frente c μ F l).val (frente c μ F t).val := by
  induction h with
  | nil => exact Frente.fin_pareja _ _
  | saltar _ ih => exact ih
  | @izq g l t ex s h ih =>
    have u : (frente c μ F t).val.nivel ≤ l.length := by
      rw [h.longitud]
      exact (frente c μ F t).property
    refine ih.privada (frente c μ F l).property u (z.buena g) ?_ ?_
    · rwa [z.sitio]
    rwa [z.sitio,z.frente_zona]
  | @der g l t ex s h ih =>
    have u : (frente c μ F l).val.nivel ≤ t.length := by
      rw [← h.longitud]
      exact (frente c μ F l).property
    refine ih.derecha u (frente c μ F t).property (z.buena g) ?_ ?_
    · rwa [z.sitio]
    rwa [z.sitio,z.frente_zona]
  | @ambos g u l t f s w h ih =>
    have ht := (frente c μ F t).property
    have ht' : (frente c μ F t).val.nivel ≤ l.length := h.longitud.symm ▸ ht
    have eq : ((frente c μ F t).val.compartido ht' (F u)) =
        (frente c μ F t).val.compartido ht (F u) := by
      generalize (frente c μ F t).val = y at *
      exact congrArg (fun d : {n // y.nivel≤n} => y.compartido d.property (F u))
        (show (⟨l.length,ht'⟩ : {n // y.nivel≤n})=⟨t.length,ht⟩ from Subtype.ext h.longitud)
    change Frente.Pareja i a b c ((frente c μ F l).val.compartido
      (frente c μ F l).property (F g)) ((frente c μ F t).val.compartido ht (F u))
    rw [← eq]
    apply ih.comun _ _ (z.junta f)
    · rwa [z.sitio,z.frente_zona]
    rwa [z.sitio,z.frente_zona]

def en_lista (c : Cierre T B) (x : Estado T μ n) (F : G → Rama A) (l : Pauta G n) :
    Rama B :=
  let L := frente c μ F l.val
  ⟨L.val.corre x (L.property.trans l.property.le),L.val.zona⟩

theorem Traduce.lee_lista (z : Traduce μ p D F) (c : Cierre T B) {x : Estado T μ n}
    (e : fondo x r) (l : Pauta G n) :
    Proyecta (Aux.grande c p r x) (Paquete (lee D l.val)) (en_lista c x F l).juego := by
  intro W E K w h
  have y := Interpreta.consigna h
  apply z.frente_lee c l.val e ((frente c μ F l.val).property.trans l.property.le)
  refine Interpreta.mono y ?_
  intro m v g
  rwa [Paquete,vuelve] at g

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Realiza.frente_junta
#print axioms Particion592.Interaccion.Traduce.lee_lista
