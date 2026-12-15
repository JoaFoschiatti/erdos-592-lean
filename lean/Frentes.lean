import Repetir

/-!
# Acoplar dos listas de longitud aún no determinada

Un frente conjunto permite acoplar las dos tareas para cualquier
estado con la capacidad del grado que se está usando. Para las
etiquetas privadas se permite un número positivo de hijos decidido
sobre la marcha. La siguiente oferta de la otra vista sigue pendiente.
-/
noncomputable section
open Set Filter Ordinal
namespace Particion592.Interaccion.Frente
open Proyecciones Proceso Reflejo

variable {Q A B V : Type} {T : Arbol Q A} {μ : Ultrafilter A} {n j : ℕ} {r : O}
   {C : Cierre T B} {L R : Frente T μ B} {H J : Rama A} {x : Estado T μ n}
   {i a b : Actor} {k l : B → Dialogo V}

structure Pareja (i a b : Actor) (C : Cierre T B) (L R : Frente T μ B) : Prop where
  izq : Valido C L
  der : Valido C R
  junta : ∀ {n} (x : Estado T μ n) (h : L.nivel≤n) (g : R.nivel≤n), activo x →
    Concierto i a b L.zona R.zona (terminado C x) (L.corre x h) (R.corre x g)

theorem Pareja.girar (p : Pareja i a b C L R) : Pareja i b a C R L :=
  ⟨p.der,p.izq,fun x h g t => (p.junta x g h t).girar⟩

theorem fin_pareja (C : Cierre T B) (μ : Ultrafilter A) :
    Pareja i a b C (fin C μ) (fin C μ) := by
  have e := fin_valido C μ
  refine ⟨e,e,?_⟩
  intro n x h g t
  refine ⟨e.emite h,e.emite g,e.transmite x h t,e.transmite x g t,?_⟩
  intro V k l _ _ e
  rw [← termino_cambia C x h] at e
  exact responder_comun (μ:=medir x h) e

theorem Pareja.comun (p : Pareja i a b C L R) (h : L.nivel≤j) (g : R.nivel≤j)
    (v : Afin i a b μ H J) (s : Precede H.zona R.zona) (t : Precede J.zona L.zona) :
    Pareja i a b C (L.compartido h H) (R.compartido g J) := by
  have d := p.izq.compartido h ⟨v.izq,v.trans1⟩
  have e := p.der.compartido g ⟨v.der,v.trans2⟩
  refine ⟨d,e,?_⟩
  intro n x u w act
  refine ⟨d.emite u,e.emite w,d.transmite _ _ act,e.transmite _ _ act,?_⟩
  intro V k l zl zr z
  change Previa (H.zona ∪ L.zona) l at zl
  change Previa (J.zona ∪ R.zona) k at zr
  change j+1≤n at u
  let P := {y : X T μ j | Acopla i a b (k (C.fin (lugar y))) (l (C.fin (lugar y)))}
  have hp : P ∈ medir x (Nat.le_of_succ_le u) := by
    rw [← termino_cambia C x (Nat.le_of_succ_le u)] at z
    exact z
  apply responder_comun (μ:=medir x u)
  filter_upwards [especial_permite C act u hp] with y hy
  apply v.continuaciones (fun _ => p.izq.emite h) (fun _ => p.der.emite g) s t
      (zl.restringir subset_union_left) (zr.restringir subset_union_left)
  filter_upwards [hy] with m hm
  exact (p.junta _ h g hm.1.1).tocar _ _ (zl.restringir subset_union_right)
      (zr.restringir subset_union_right) hm.2

/-- Oferta de la vista que espera. Su conjunto de respuestas ya está
fijado, aunque el ultrafiltro corriente vaya cambiando. -/
def espera (R : Frente T μ B) (l : B → Dialogo V) (S : Set (X T μ R.nivel))
    (u : S.Nonempty) : Dialogo V :=
  .responde S (nonempty_coe_sort.mpr u) (fun y => (R.despues y.val).leer l)

theorem espera_antes (e : Valido C R) (s : Precede H.zona R.zona)
    (z : Previa H.zona l) {S : Set (X T μ R.nivel)} (u : S.Nonempty) :
    ∀ t ∈ H.zona, antes t (R.espera l S u) := by
  intro t ht r v c
  cases c with
  | responde y q => exact a_tiempo (e.zona y.val) s z t ht _ _ q

def test (C : Cierre T B) (R : Frente T μ B) (g : R.nivel≤n)
    (S : Set (X T μ R.nivel)) (i a b : Actor) (k l : B → Dialogo V) : Set (X T μ n) :=
  {y | volver T μ g y ∈ S ∧ Acopla i a b (k (C.fin (lugar y))) (l (C.fin (lugar y)))}

theorem test_mem (g : R.nivel≤n) {S : Set (X T μ R.nivel)} (m : S ∈ medir x g)
    (u : ∀ᶠ w in terminado C x, Acopla i a b (k w) (l w)) :
    test C R g S i a b k l ∈ x := inter_mem (Ultrafilter.mem_map.mp m)
      (Ultrafilter.mem_map.mp u)

theorem test_separar (g : R.nivel≤n) {S : Set (X T μ R.nivel)}
    (u : test C R g S i a b k l ∈ x) : S ∈ medir x g ∧
    ∀ᶠ w in terminado C x, Acopla i a b (k w) (l w) :=
  ⟨Ultrafilter.mem_map.mpr (mem_of_superset u fun _ e => e.1),
   Ultrafilter.mem_map.mpr (mem_of_superset u fun _ e => e.2)⟩

theorem Pareja.con_espera (p : Pareja i a b C L R) (h : L.nivel≤n) (g : R.nivel≤n)
    (a1 : activo x) (b1 : debajo x r) (d : H.valida μ) (v : Exclusiva i a b H.zona)
    (s : Precede H.zona R.zona) (zl : Previa (H.zona ∪ L.zona) l) (zr : Previa R.zona k)
    {S : Set (X T μ R.nivel)} (u : S.Nonempty) (e : test C R g S i a b k l ∈ x) :
    Acopla i a b ((L.repetir h H r x).leer k) (R.espera l S u) := by
  induction r using WellFoundedLT.induction generalizing x with
  | ind r ih =>
    rw [repetir,leer]
    apply Acopla.pide1
    intro mas
    cases mas
    · obtain ⟨m,z⟩ := test_separar g e
      have w := (p.junta _ h g a1).tocar k l (zl.restringir subset_union_right) zr z
      exact w.espera ⟨S,(show ∀ᶠ y in medir x g, y ∈ S from m).frequently⟩
    simp only [↓reduceIte,leer]
    apply aceptar
    filter_upwards [repite_permite C b1 e] with y hy
    rw [ite_eq_left hy.1,leer_ligar]
    apply solo d.1 d.2 v (espera_antes p.der s (zl.restringir subset_union_left) u)
    filter_upwards [hy.2] with w hw
    exact ih _ hy.1 hw.1.1 hw.1.2 hw.2

theorem Pareja.privada (p : Pareja i a b C L R) (h : L.nivel≤j) (g : R.nivel≤j)
    (d : H.valida μ) (v : Exclusiva i a b H.zona) (s : Precede H.zona R.zona) :
    Pareja i a b C (L.privado h H) R := by
  have e := p.izq.privado h d
  refine ⟨e,p.der,?_⟩
  intro n x u w act
  refine ⟨e.emite u,p.der.emite w,e.transmite _ _ act,p.der.transmite _ _ act,?_⟩
  intro V k l zl zr z
  change Previa (H.zona ∪ L.zona) l at zl
  change j+1≤n at u
  apply Acopla.pide2
  intro S
  have m : S.val ∈ medir x w := Ultrafilter.frequently_iff_eventually.mp S.property
  let Y := R.espera l S.val S.property.exists
  have em : ∀ t ∈ H.zona, antes t Y :=
    espera_antes p.der s (zl.restringir subset_union_left) _
  have P : test C R g S.val i a b k l ∈ medir x (Nat.le_of_succ_le u) := by
    apply test_mem
    · rwa [medir_dos]
    rwa [termino_cambia]
  simp only [corre,privado,leer]
  apply aceptar
  filter_upwards [especial_permite C act u P] with y hy
  rw [leer_ligar]
  apply solo d.1 d.2 v em
  filter_upwards [hy] with m hm
  exact p.con_espera h g hm.1.1 hm.1.2 d v s zl zr _ hm.2

theorem Pareja.derecha (p : Pareja i a b C L R) (h : L.nivel≤j) (g : R.nivel≤j)
    (d : J.valida μ) (v : Exclusiva i b a J.zona) (s : Precede J.zona L.zona) :
    Pareja i a b C L (R.privado g J) :=
  (p.girar.privada g h d v s).girar

end Particion592.Interaccion.Frente
#print axioms Particion592.Interaccion.Frente.Pareja.comun
#print axioms Particion592.Interaccion.Frente.Pareja.privada
#print axioms Particion592.Interaccion.Frente.Pareja.derecha
