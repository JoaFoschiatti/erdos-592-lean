import Acoplar
import Partidas

/-!
# Consultas regidas por filtros

Una respuesta puede quedar pendiente en una vista mientras la otra
construye una parte de su valor. Una oferta consiste en un conjunto
frecuente de respuestas del que el Constructor elige un elemento.
-/
noncomputable section
open Filter Set
namespace Particion592.Interaccion
open Reflejo

variable {A B V I : Type} {i a b : Actor} {s : Senal} {l : Lista} {v : V}
  {x y : Dialogo V} {F : Filter A} {μ : Ultrafilter A} {k : A → Dialogo V}

def Oferta (F : Filter A) := {S : Set A // ∃ᶠ x in F, x ∈ S}

def responder (S : Oferta F) (k : A → Dialogo V) : Dialogo V :=
  .responde S.val (nonempty_coe_sort.mpr S.property.exists) fun v => k v.val

def pedir (F : Filter A) (k : A → Dialogo V) : Dialogo V :=
  .elige (Oferta F) (fun S => responder S k)

theorem responder_antes (S : Oferta F) (h : ∀ v, antes s (k v)) : antes s (responder S k) := by
  intro l v c
  cases c with
  | responde x e => exact h x.val l v e

theorem pedir_antes (h : ∀ v, antes s (k v)) : antes s (pedir F k) := by
  intro l v c
  cases c with
  | elige S e => exact responder_antes S h l v e

theorem de_oferta (S : Oferta F) (h : Camino (responder S k) l v) :
    Camino (pedir F k) l v := Camino.elige S h

theorem juego_pedir {c : Criterio V} {z : Vista V} :
    Favorable c (.abierta l (pedir F k)) z ↔
    ∃ᶠ u in F, Favorable c (.abierta l (k u)) z := by
  constructor
  · intro h
    obtain ⟨S,p⟩ := h.solicita
    exact S.property.mono fun x hx => p.permite ⟨x,hx⟩
  intro h
  let S : Oferta F := ⟨{x | Favorable c (.abierta l (k x)) z},h⟩
  exact .elige S (.responde (fun x => x.property))

theorem rechazo {c : Criterio V} {z : Vista V}
    (h : ¬Favorable c (.abierta l (pedir F k)) z) :
    ∀ᶠ u in F, ¬Favorable c (.abierta l (k u)) z :=
  not_frequently.mp (mt juego_pedir.mpr h)

theorem Acopla.flip (h : Acopla i a b x y) : Acopla i b a y x := by
  induction h with
  | fin p t => exact .fin p t
  | izq p t u w e _ ih => exact .der p t w u e ih
  | der p t u w e _ ih => exact .izq p t w u e ih
  | ambas p t u w _ ih => exact .ambas p t w u ih
  | pide1 _ ih => exact .pide2 ih
  | pide2 _ ih => exact .pide1 ih
  | da1 v _ ih => exact .da2 v ih
  | da2 v _ ih => exact .da1 v ih

theorem con_oferta (S : Oferta F) (h : ∃ u ∈ S.val, Acopla i a b (k u) y) :
    Acopla i a b (responder S k) y := by
  obtain ⟨v,t,r⟩ := h
  exact .da1 ⟨v,t⟩ r

theorem aceptar (h : ∀ᶠ u in F, Acopla i a b (k u) y) : Acopla i a b (pedir F k) y := by
  apply Acopla.pide1
  intro S
  exact con_oferta S (S.property.and_eventually h).exists

theorem aceptar_dos {L : Filter B} {p : B → Dialogo V}
    (f : ∀ S : Oferta F, ∀ T : Oferta L, ∃ u ∈ S.val, ∃ v ∈ T.val, Acopla i a b (k u) (p v)) :
    Acopla i a b (pedir F k) (pedir L p) := by
  refine .pide1 fun S => .pide2 fun T => ?_
  obtain ⟨u,r,v,t,e⟩ := f S T
  exact .da1 ⟨u,r⟩ (.da2 ⟨v,t⟩ e)

theorem responder_comun {p : A → Dialogo V}
    (h : ∀ᶠ v in μ, Acopla i a b (k v) (p v)) :
    Acopla i a b (pedir μ k) (pedir μ p) := by
  apply aceptar_dos
  intro S T
  obtain ⟨u,l,r,t⟩ := ((Ultrafilter.frequently_iff_eventually.mp S.property).and
    ((Ultrafilter.frequently_iff_eventually.mp T.property).and h)).exists
  exact ⟨u,l,u,r,t⟩

/-- Se puede fijar una oferta antes de ejecutar cualquiera de los pasos
de la otra vista. La condición «antes» se conserva al restringirla. -/
theorem Acopla.fijar1 {f : I → Dialogo V} (h : Acopla i a b (.elige I f) y) (u : I) :
    Acopla i a b (f u) y := by
  generalize e : Dialogo.elige I f = x at h
  induction h with
  | fin | izq | ambas | da1 => contradiction
  | der p t g q z _ ih =>
    cases e
    exact .der p t g q (fun l v c => z l v (.elige u c)) (ih rfl)
  | pide1 h =>
    cases e
    exact h u
  | pide2 _ ih => exact .pide2 fun z => ih z e
  | da2 v _ ih => exact .da2 v (ih e)

theorem Acopla.fijar2 {f : I → Dialogo V} (h : Acopla i a b x (.elige I f)) (u : I) :
    Acopla i a b x (f u) := (h.flip.fijar1 u).flip

theorem Acopla.espera (h : Acopla i a b x (pedir F k)) (S : Oferta F) :
    Acopla i a b x (responder S k) := h.fijar2 S

end Particion592.Interaccion
#print axioms Particion592.Interaccion.juego_pedir
#print axioms Particion592.Interaccion.Acopla.espera
#print axioms Particion592.Interaccion.responder_comun
