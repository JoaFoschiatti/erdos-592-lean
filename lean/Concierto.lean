import Procesos

/-!
# Composición de las tareas acoplables

La transmisión simultánea sirve también si el valor del hijo interviene
en la continuación de la lista de la que forma parte.
-/
noncomputable section
open Filter Set
namespace Particion592.Interaccion
open Reflejo Proceso

variable {A B V : Type} {p q : Proceso A} {S T R W : Banda}
  {μ : Ultrafilter A} {i a b : Actor} {s : Senal}

structure Concierto (i a b : Actor) (S T : Banda)
    (μ : Ultrafilter A) (p q : Proceso A) : Prop where
  izq : p.senales S
  der : q.senales T
  trans1 : p.transmite μ
  trans2 : q.transmite μ
  tocar : ∀ {V : Type} (x y : A → Dialogo V), Previa S y → Previa T x →
    (∀ᶠ v in μ, Acopla i a b (x v) (y v)) → Acopla i a b (p.leer x) (q.leer y)

namespace Concierto

theorem girar (h : Concierto i a b S T μ p q) : Concierto i b a T S μ q p where
  izq := h.der
  der := h.izq
  trans1 := h.trans2
  trans2 := h.trans1
  tocar x y z t w := (h.tocar y x t z (w.mono fun _ e => e.flip)).flip

theorem ampliar (h : Concierto i a b S T μ p q) (u : S ⊆ R) (v : T ⊆ W) :
    Concierto i a b R W μ p q where
  izq := senales_mono h.izq u
  der := senales_mono h.der v
  trans1 := h.trans1
  trans2 := h.trans2
  tocar x y z t := h.tocar x y (z.restringir u) (t.restringir v)

theorem pasivo (μ : Ultrafilter A) : Concierto i a b ∅ ∅ μ (mudo μ) (mudo μ) where
  izq := mudo_senales _ _
  der := mudo_senales _ _
  trans1 := mudo_transmite _
  trans2 := mudo_transmite _
  tocar _ _ _ _ h := responder_comun h

theorem unilateral (h : p.senales S) (e : p.transmite μ) (g : Exclusiva i a b S) :
    Concierto i a b S ∅ μ p (mudo μ) where
  izq := h
  der := mudo_senales _ _
  trans1 := e
  trans2 := mudo_transmite _
  tocar x y z _ w := by
    change Acopla i a b (p.leer x) (pedir μ y)
    refine .pide2 fun Q => ?_
    apply solo h e g (fun s hs => responder_antes Q (z s hs))
    filter_upwards [w,Ultrafilter.frequently_iff_eventually.mp Q.property] with v hv q
    exact .da2 ⟨v,q⟩ hv

theorem continuaciones (h : Concierto i a b S T μ p q)
    {x y : A → Proceso B} {k l : B → Dialogo V}
    (ux : ∀ v, (x v).senales R) (uy : ∀ v, (y v).senales W)
    (os : Precede S W) (ot : Precede T R) (ks : Previa S l) (kt : Previa T k)
    (u : ∀ᶠ v in μ, Acopla i a b ((x v).leer k) ((y v).leer l)) :
    Acopla i a b ((p.ligar x).leer k) ((q.ligar y).leer l) := by
  rw [leer_ligar,leer_ligar]
  exact h.tocar _ _ (fun s hs v => a_tiempo (uy v) os ks s hs)
    (fun s hs v => a_tiempo (ux v) ot kt s hs) u

theorem producto (h : Concierto i a b S T μ p q)
    {x y : A → Proceso B} {ν : A → Ultrafilter B}
    (ux : ∀ v, (x v).senales R) (uy : ∀ v, (y v).senales W)
    (os : Precede S W) (ot : Precede T R)
    (u : ∀ᶠ v in μ, Concierto i a b R W (ν v) (x v) (y v)) :
    Concierto i a b (S ∪ R) (T ∪ W) (μ.bind ν) (p.ligar x) (q.ligar y) where
  izq := senales_ligar (senales_mono h.izq subset_union_left)
    (fun v => senales_mono (ux v) subset_union_right)
  der := senales_ligar (senales_mono h.der subset_union_left)
    (fun v => senales_mono (uy v) subset_union_right)
  trans1 := by
    intro P e
    rw [cumple_ligar]
    apply h.trans1
    change ∀ᶠ v in μ, ∀ᶠ w in ν v, P w at e
    filter_upwards [u,e] with v hv he
    exact hv.trans1 P he
  trans2 := by
    intro P e
    rw [cumple_ligar]
    apply h.trans2
    change ∀ᶠ v in μ, ∀ᶠ w in ν v, P w at e
    filter_upwards [u,e] with v hv he
    exact hv.trans2 P he
  tocar := by
    intro V k l z t hkl
    apply continuaciones h ux uy os ot (z.restringir subset_union_left)
      (t.restringir subset_union_left)
    change ∀ᶠ v in μ, ∀ᶠ w in ν v, Acopla i a b (k w) (l w) at hkl
    filter_upwards [u,hkl] with v hv he
    exact hv.tocar _ _ (z.restringir subset_union_right)
      (t.restringir subset_union_right) he

theorem valor (x : A) : Concierto i a b ∅ ∅ (pure x) (da x) (da x) where
  izq := trivial
  der := trivial
  trans1 _ h := h
  trans2 _ h := h
  tocar _ _ _ _ h := h

theorem llevar (h : Concierto i a b S T μ p q) (f : A → B) :
    Concierto i a b S T (μ.map f) (p.ligar (da ∘ f)) (q.ligar (da ∘ f)) where
  izq := senales_ligar h.izq fun _ => trivial
  der := senales_ligar h.der fun _ => trivial
  trans1 P e := (cumple_ligar _ _ _).mpr (h.trans1 (P ∘ f) e)
  trans2 P e := (cumple_ligar _ _ _).mpr (h.trans2 (P ∘ f) e)
  tocar := by
    intro V k l u v e
    rw [leer_ligar,leer_ligar]
    exact h.tocar (k ∘ f) (l ∘ f) (fun s hs _ => u s hs _) (fun s hs _ => v s hs _) e

theorem fin {e : Senal} (h : Concierto i a b S T μ p q) (act : e.evento.actor=i)
    (term : e.evento.finaliza=true)
    (z : ∀ s ∈ S ∪ T, s.tiempo < e.tiempo) :
    Acopla i a b (p.leer (.termina e)) (q.leer (.termina e)) := by
  have u : Previa (S ∪ T) (Dialogo.termina (V:=A) e) := by
    intro s hs v l w c t ht
    cases c
    rw [List.mem_singleton] at ht
    exact ht.symm ▸ z s hs
  exact h.tocar _ _ (u.restringir subset_union_left) (u.restringir subset_union_right)
    (Eventually.of_forall fun _ => .fin act term)

end Concierto

def hoja (μ : Ultrafilter A) (s : Senal) : Proceso A :=
  consulta μ fun x => marca s (da x)

theorem hoja_senales (μ : Ultrafilter A) (s : Senal) : (hoja μ s).senales {s} :=
  fun _ => ⟨rfl,trivial⟩

theorem hoja_transmite (μ : Ultrafilter A) (s : Senal) : (hoja μ s).transmite μ :=
  fun _ h => h

theorem hoja_compartida (μ : Ultrafilter A)
    (act : s.evento.actor=i) (u : s.evento.finaliza=false)
    (v : s.evento.cede a=true) (w : s.evento.cede b=true) :
    Concierto i a b {s} {s} μ (hoja μ s) (hoja μ s) where
  izq := hoja_senales _ _
  der := hoja_senales _ _
  trans1 := hoja_transmite _ _
  trans2 := hoja_transmite _ _
  tocar _ _ _ _ h := responder_comun (h.mono fun _ e => .ambas act u v w e)

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Concierto.producto
#print axioms Particion592.Interaccion.Concierto.unilateral
#print axioms Particion592.Interaccion.hoja_compartida
