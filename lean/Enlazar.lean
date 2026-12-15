import Valores

/-!
# Proyección compatible con continuaciones dependientes de un hijo

Para transmitir un adorno al comienzo del hijo siguiente hay que
poder elegir las señales del hijo anterior. Se usa la disyunción
finita una vez conocido su dato de forma.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso

def Interpreta {A M : Type} {W : Type 1} (p : Aux A M) (E : Entorno W)
    (R : Adorno M) (K : A → Lista → W → Prop) (w : W) :=
  p.eval E (fun v _ t => ∃ l, R v.2 l ∧ K v.1 l t) w

def Fijo {M : Type} (m : M) : Adorno M := fun n l => n=m ∧ l=[]
def Presente {M : Type} (R : Adorno M) : Adorno (Option M) :=
  fun u l => ∃ m, u=some m ∧ R m l
def Paquete {M : Type} (R : Adorno (List M)) : Adorno (Option (Grupo M)) :=
  fun u l => R (desplegar u) l

variable {A B C M N L : Type} {μ : Ultrafilter A} {W : Type 1}
  {E : Entorno W} {w : W} {p : Aux A M} {q : A → Aux B N}
  {f : A → B → C} {g : M → N → L} {P : Proceso A} {Q : A → Proceso B}
  {R : Adorno M} {S : Adorno N} {T U : Adorno L} {K : C → Lista → W → Prop}

theorem pocos_fijo (m : M) : Pocos (Fijo m) := by
  intro b
  exact Finite.of_injective (fun _ => ()) (fun x y _ => Subtype.ext
    (x.property.2.trans y.property.2.symm))

theorem Pocos.presente (h : Pocos R) : Pocos (Presente R) := by
  intro n
  cases n with
  | none =>
    exact Finite.of_injective (fun _ => ()) (by
      intro x
      obtain ⟨_,t,_⟩ := x.property
      contradiction)
  | some m =>
    let g : {l // Presente R (some m) l} → {l // R m l} :=
      fun t => ⟨t.val,by simpa [Presente] using t.property⟩
    let _ := h m
    exact Finite.of_injective g (fun _ _ e => Subtype.ext (congrArg (fun t : {l // R m l} => t.val) e))

theorem Interpreta.mono {p : Aux C L} (h : Interpreta p E T K w)
    (u : ∀ m l, T m l → U m l) : Interpreta p E U K w := by
  refine eval_mono ?_ h
  rintro _ _ _ ⟨l,t,e⟩
  exact ⟨l,u _ _ t,e⟩

theorem Interpreta.partir {p : Aux C L}
    (h : Interpreta p E (fun m l => T m l ∨ U m l) K w) :
    Interpreta p E T K w ∨ Interpreta p E U K w := by
  apply (eval_union _ _ _ _ _).mp
  refine eval_mono ?_ h
  rintro _ _ _ ⟨l,t,e⟩
  exact t.imp (fun g => ⟨l,g,e⟩) (fun g => ⟨l,g,e⟩)

theorem Interpreta.consigna {p : Aux C M} {f : M → L}
    (h : Interpreta (Aux.consigna p f) E T K w) :
    Interpreta p E (fun m l => T (f m) l) K w := by
  rw [Interpreta,Aux.consigna,eval_ligar] at h
  exact h

theorem Interpreta.unir (h : Interpreta (Aux.unir p q f g) E T K w) :
    p.eval E (fun u _ t => Interpreta (q u.1) E (fun n l => T (g u.2 n) l)
      (K ∘ f u.1) t) w := by
  rw [Interpreta,Aux.unir,eval_ligar] at h
  refine eval_mono ?_ h
  intro u _ t e
  rw [eval_ligar] at e
  exact e

theorem Interpreta.fijar {I : Type} [Finite I] {p : Aux C L} {d : I → Adorno L}
    (h : Interpreta p E (fun m l => ∃ i, d i m l) K w) :
    ∃ i, Interpreta p E (d i) K w := by
  apply (eval_finito p E (fun i u _ t => ∃ l, d i u.2 l ∧ K u.1 l t) w).mp
  refine eval_mono ?_ h
  rintro _ _ _ ⟨l,⟨i,e⟩,z⟩
  exact ⟨i,l,e,z⟩

def Compone (R : Adorno M) (S : Adorno N) (g : M → N → L) (T : Adorno L) :=
  ∀ m n l, T (g m n) l → ∃ r, R m r ∧ ∃ t, S n t ∧ l=r++t

theorem Interpreta.primera (h : Interpreta (Aux.unir p q f g) E T K w)
    (u : Compone R S g T) (b : Pocos R) :
    Interpreta p E R (fun v l t =>
      Interpreta (q v) E S (fun z r => K (f v z) (l++r)) t) w := by
  refine eval_mono ?_ h.unir
  intro v _ t e
  let _ := b v.2
  let d := fun (j : {l // R v.2 l}) (y : B × N) (_ : Lista) (w : W) =>
    ∃ r, S y.2 r ∧ K (f v.1 y.1) (j.val++r) w
  have z : (q v.1).eval E (fun y l w => ∃ j, d j y l w) t := by
    refine eval_mono ?_ e
    rintro y _ w ⟨l,r,a⟩
    obtain ⟨s,hs,t',ht,rfl⟩ := u _ _ _ r
    exact ⟨⟨s,hs⟩,t',ht,a⟩
  obtain ⟨j,e⟩ := (eval_finito _ _ _ _).mp z
  exact ⟨_,j.property,e⟩

theorem Proyecta.unir (t : (Aux.olvida p).transmite μ) (a : Proyecta p R P)
    (b : Pocos R) (d : ∀ᶠ v in μ, Proyecta (q v) S (Q v))
    (u : Compone R S g T) :
    Proyecta (Aux.unir p q f g) T (P.ligar (fun v => (Q v).ligar (da ∘ f v))) := by
  intro W E K w h
  rw [eval_ligar]
  apply a
  have x := Interpreta.primera h u b
  refine eval_mono ?_ (Aux.agrega_valor t d x)
  rintro v _ t ⟨e,l,m,z⟩
  refine ⟨l,m,?_⟩
  rw [eval_ligar]
  simp only [Function.comp_apply,eval,List.append_nil]
  exact e E _ _ z

theorem Proyecta.blanco (μ : Ultrafilter A) (m : M) :
    Proyecta (Aux.blanco μ m) (Fijo m) (mudo μ) := by
  intro W E K w h
  rw [eval_mudo]
  change ∃ᶠ v in μ, ∃ l, Fijo m m l ∧ K v l w at h
  filter_upwards [Ultrafilter.frequently_iff_eventually.mp h] with v hv
  obtain ⟨_,⟨_,rfl⟩,e⟩ := hv
  exact e

theorem Proyecta.inicio (U : Ultrafilter ℕ) (s : Senal) :
    Proyecta (Aux.inicio U) (Presente (fun _ l => l=[s])) (hoja U s) := by
  intro W E K w h
  rw [Aux.inicio,eval] at h
  rw [hoja,eval]
  refine h.mono ?_
  rintro v ⟨b,e⟩
  cases b
  · obtain ⟨_,⟨_,a,_⟩,_⟩ := e
    contradiction
  change E.turno _ w at e
  rw [eval]
  refine E.mono ?_ e
  rintro t ⟨_,⟨_,_,rfl⟩,g⟩
  exact g

theorem Proyecta.omite_hoja (U : Ultrafilter ℕ) :
    Proyecta (Aux.inicio U) (Fijo none) (mudo U) := by
  intro W E K w h
  rw [Aux.inicio,eval] at h
  rw [eval_mudo]
  filter_upwards [Ultrafilter.frequently_iff_eventually.mp h] with v hv
  obtain ⟨b,e⟩ := hv
  cases b
  · obtain ⟨_,⟨_,rfl⟩,z⟩ := e
    exact z
  simp only [↓reduceIte,eval] at e
  have a := E.mono (q:=fun _ => False) (by rintro t ⟨_,⟨a,_⟩,_⟩;contradiction) e
  exact (E.vacio _ a).elim

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Proyecta.unir
#print axioms Particion592.Interaccion.Proyecta.inicio
