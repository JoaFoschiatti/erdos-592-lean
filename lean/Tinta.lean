import Recuento
import Enlazar
import Mathlib.Data.Fintype.Powerset

/-!
# Reasignar las señales de un tramo privado

Para las operaciones de uno y dos sumandos usaremos una sola marca
común por vértice. Las otras marcas se pueden teñir con cualquiera de
las señales de una banda finita. La asignación también puede fijarse
después de describir la forma de la palabra.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion.Espina
open Proceso

variable {A M : Type} {p : Proceso A} {W : Type 1} {E : Entorno W} {w : W}
  {K : A → Lista → W → Prop} {S : Banda} {n : ℕ}

def Tono (S : Banda) (n : ℕ) (l : Lista) :=
  l.length=n ∧ ∀ s ∈ l, s ∈ S

def tono (S : Banda) (u : M → ℕ) : Adorno M := fun v => Tono S (u v)

theorem pocos_tonos [Finite S] (n : ℕ) : Finite {l // Tono S n l} := by
  classical
  let f : {l // Tono S n l} → Fin n → S := fun l i =>
    let j : Fin l.val.length := ⟨i.val,l.property.1.symm ▸ i.isLt⟩
    ⟨l.val.get j,l.property.2 _ (List.get_mem _ _)⟩
  let _ := Fintype.ofFinite S
  apply Finite.of_injective f
  intro l t h
  apply Subtype.ext
  apply List.ext_getElem (l.property.1.trans t.property.1.symm)
  intro j hj _
  exact congrArg Subtype.val (congrFun h ⟨j,hj.trans_eq l.property.1⟩)

theorem pocos [Finite S] (u : M → ℕ) : Pocos (tono S u) := fun _ => pocos_tonos _

theorem incluir (h : p.eval E K w) :
    p.eval E (fun v l t => Sale p v l.length ∧ K v l t) w := by
  induction p generalizing K w with
  | da x => exact ⟨.da x,h⟩
  | elige _ _ ih =>
    obtain ⟨i,e⟩ := h
    exact ⟨i,eval_mono (fun _ _ _ z => ⟨.elige i z.1,z.2⟩) (ih i e)⟩
  | consulta _ _ ih =>
    exact h.mono fun i e => eval_mono (fun _ _ _ z => ⟨.consulta i z.1,z.2⟩) (ih i e)
  | marca s p ih =>
    rw [eval] at h ⊢
    apply Entorno.mono _ h
    intro t e
    exact eval_mono (fun _ _ _ z => ⟨.marca z.1,z.2⟩) (ih e)

def pinta (S : Banda) : Proceso A → Proceso A
  | .da v => .da v
  | .elige I f => .elige I (fun i => pinta S (f i))
  | .consulta F f => .consulta F (fun i => pinta S (f i))
  | .marca _ p => .elige S (fun s => .marca s.val (pinta S p))

theorem pinta_emite (S : Banda) (p : Proceso A) : (pinta S p).senales S := by
  induction p with
  | da => exact trivial
  | elige _ _ ih | consulta _ _ ih => exact ih
  | marca _ _ ih => exact fun s => ⟨s.property,ih⟩

theorem pinta_cumple (S : Banda) {P : A → Prop} (h : p.cumple P) :
    (pinta S p).cumple P := by
  induction p with
  | da => exact h
  | elige _ _ ih => exact fun j => ih j (h j)
  | consulta _ _ ih => exact h.mono ih
  | marca _ _ ih => exact fun _ => ih h

theorem pintar [Finite S] (h : p.eval E
    (fun v l t => ∃ r, Tono S l.length r ∧ K v r t) w) :
    (pinta S p).eval E K w := by
  induction p generalizing K w with
  | da x =>
    obtain ⟨r,⟨m,_⟩,t⟩ := h
    have e : r=[] := List.length_eq_zero_iff.mp m
    subst r;exact t
  | elige _ _ ih =>
    obtain ⟨j,e⟩ := h
    exact ⟨j,ih j e⟩
  | consulta _ _ ih => exact h.mono fun j e => ih j e
  | marca s p ih =>
    rw [eval] at h
    rw [pinta,eval]
    let f := fun (u : S) (v : A) (l : Lista) (t : W) =>
      ∃ r, Tono S l.length r ∧ K v (u.val::r) t
    have e : ∃ u : S, E.turno (p.eval E (f u)) w := by
      rw [← Entorno.finito]
      refine E.mono ?_ h
      intro t a
      rw [← eval_finito]
      refine eval_mono ?_ a
      rintro v l t ⟨r,⟨len,sub⟩,k⟩
      cases r with
      | nil => contradiction
      | cons u r =>
        obtain ⟨m,h⟩ := List.forall_mem_cons.mp sub
        exact ⟨⟨u,m⟩,r,⟨Nat.succ.inj len,h⟩,k⟩
    obtain ⟨u,v⟩ := e
    exact ⟨u,E.mono (fun _ a => ih (K:=fun v l => K v (u.val::l)) a) v⟩

def tintar (S : Banda) (p : Aux A M) : Rama A := ⟨Aux.olvida (pinta S p),S⟩

theorem tinta_valida {p : Aux A M} {μ : Ultrafilter A} (S : Banda)
    (h : (Aux.olvida p).transmite μ) : (tintar S p).valida μ := by
  refine ⟨senales_ligar (pinta_emite S p) (fun _ => trivial),?_⟩
  intro P e
  have u := h P e
  rw [tintar,Aux.olvida,cumple_ligar]
  rw [Aux.olvida,cumple_ligar] at u
  exact pinta_cumple S u

theorem tinta_proyecta [Finite S] {p : Aux A M} {u : M → ℕ}
    (h : Cuenta p u) : Proyecta p (tono S u) (tintar S p).juego := by
  intro W E K w x
  rw [tintar,Aux.olvida,eval_ligar]
  apply pintar
  refine eval_mono ?_ (incluir x)
  rintro v l t ⟨y,r,⟨a,b⟩,d⟩
  exact ⟨r,⟨a.trans (h _ _ y),b⟩,by simpa only [eval,List.append_nil] using d⟩

theorem sin_pasos (h : p.eval E (fun v l t => l=[] ∧ K v l t) w) :
    p.eval E (fun v _ _ => K v [] w) w := by
  induction p with
  | da => exact h.2
  | elige _ _ ih =>
    obtain ⟨i,e⟩ := h
    exact ⟨i,ih i e⟩
  | consulta _ _ ih => exact h.mono ih
  | marca s p _ =>
    rw [eval] at h
    apply False.elim
    apply E.vacio w
    refine E.mono ?_ h
    intro t e
    obtain ⟨_,_,_,n,_⟩ := eval_alguno e
    contradiction

theorem sin_marcas {p : Aux A M} {u : M → ℕ} {μ : Ultrafilter A}
    (h : Cuenta p u) (e : (Aux.olvida p).transmite μ) (m : M) (z : u m=0) :
    Proyecta p (Fijo m) (mudo μ) := by
  intro W E K w x
  rw [eval_mudo]
  apply Aux.valor_frecuente (P:=fun a => K a [] w) (E:=E) (w:=w) e
  apply sin_pasos (p:=p) (E:=E) (w:=w) (K:=fun v => K v.1)
  refine eval_mono ?_ (incluir x)
  rintro v l t ⟨y,_,⟨a,rfl⟩,d⟩
  have aux := (h _ _ y).symm.trans (a ▸ z : u v.2=0)
  obtain rfl := List.length_eq_zero_iff.mp aux
  exact ⟨rfl,d⟩

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.tinta_proyecta
#print axioms Particion592.Interaccion.Espina.sin_marcas
