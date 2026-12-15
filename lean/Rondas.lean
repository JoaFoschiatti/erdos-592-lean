import Prefijos
import Mezcla

/-!
# Un registro físico da una ejecución legal

La marca de un actor es visible en su pareja con otro si este interviene
antes de que vuelva a actuar el primero. La última acción de un actor es
su terminación. El estado guarda el turno de cada pareja de actores vivos.
-/
namespace Particion592.Prefijos
open Reflejo

def tiene (i : Actor) (s : Diario) : Bool := s.any fun a => decide (a.1=i)

def primero (i j : Actor) : Diario → Actor
  | [] => menor i j
  | a::s => if a.1=i ∨ a.1=j then a.1 else primero i j s

def evento (i : Actor) (s : Diario) : Evento :=
  ⟨i,!tiene i s,fun j => decide (primero i j s=j)⟩

def anotar : Diario → Historia
  | [] => []
  | a::s => evento a.1 s :: anotar s

def Concuerda (p : Estado) (s : Diario) :=
  (∀ i, p.vivo i = tiene i s) ∧ ∀ i j, i≠j → tiene i s → tiene j s →
     p.turno (menor i j) (mayor i j) = primero i j s

variable {p : Estado} {s t l : Diario} {a b : Accion} {i j k : Actor}

theorem primero_sim (s : Diario) (i j : Actor) : primero i j s = primero j i s := by
  induction s with
  | nil => exact (menor_sim _ _).symm
  | cons a s ih =>
    simp only [primero,ih,or_comm]

theorem primero_dos (s : Diario) (i j : Actor) : primero i j s=i ∨ primero i j s=j := by
  induction s with
  | nil => simp only [primero,menor];split <;> simp
  | cons a s ih => unfold primero;split <;> assumption

theorem quitar_otro (s : Diario) (i j : Actor) :
    primero i j s = primero i j (observar i j s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : a.1=i ∨ a.1=j
    · simp [observar,primero,h]
    · simpa [observar,primero,h] using ih

theorem aparece (h : tiene i s) : tiene i (a::s) := by simp [tiene] at *;simp [h]

theorem turno_cabeza (x : Concuerda p (a::s)) : p.toca a.1 := by
  refine ⟨by rw [x.1];simp [tiene],?_⟩
  intro j ne vivo
  rw [x.1] at vivo
  exact (x.2 _ _ (Ne.symm ne) (by simp [tiene]) vivo).trans (by simp [primero])

theorem habilitado (x : Concuerda p (a::s)) (h : cambios (a::s)) :
    p.legal (evento a.1 s) := by
  refine ⟨turno_cabeza x,?_⟩
  cases s with
  | nil => exact .inl rfl
  | cons b s =>
    have n := (show a.1≠b.1 ∧ cambios (b::s) from h).1
    exact .inr ⟨b.1,Ne.symm n,by rw [x.1];simp [tiene],by simp [evento,primero]⟩

theorem traslado (h : i≠j) (s : Estado) (e : Evento) :
    (trasladar s e).turno (menor i j) (mayor i j) =
      if i=e.actor ∧ (e.finaliza || e.cede j) then j
      else if j=e.actor ∧ (e.finaliza || e.cede i) then i
      else s.turno (menor i j) (mayor i j) := by
  simp only [trasladar,menor,mayor]
  split
  · rfl
  · by_cases u : i=e.actor
    · have t : j≠e.actor := fun r => h (u.trans r.symm)
      simp [u,t]
    simp [u]

theorem seguir (x : Concuerda p (a::s)) : Concuerda (trasladar p (evento a.1 s)) s := by
  constructor
  · intro i
    by_cases c : a.1=i
    · simp [trasladar,evento,c]
    · simp [trasladar,evento,c,x.1,tiene]
  intro i j ne hi hj
  rw [traslado ne,x.2 i j ne (aparece hi) (aparece hj)]
  by_cases u : i=a.1
  · subst i
    have v := Ne.symm ne
    rcases primero_dos s a.1 j with k|k <;> simp [evento,primero,hi,k,v,ne]
  by_cases v : j=a.1
  · subst j
    have g := primero_sim s a.1 i
    rcases primero_dos s i a.1 with k|k <;> simp [evento,primero,hj,g,k,u,Ne.symm u]
  simp [evento,primero,u,v,Ne.symm u,Ne.symm v]

theorem recorrer (x : Concuerda p s) (h : cambios s) : total p (anotar s) := by
  induction s generalizing p with
  | nil =>
    refine ⟨.vacia _,?_⟩
    exact fun i => x.1 i
  | cons a s ih =>
    have u : cambios s := by
      cases s with
      | nil => trivial
      | cons => exact h.2
    obtain ⟨l,c⟩ := ih (seguir x) u
    exact ⟨.mas (habilitado x h) l,c⟩

theorem primera_reducida (r : Reduce s t) (i j : Actor) :
    primero i j s=primero i j t := by
  induction r with
  | quieto => rfl
  | unir p x a b u q ih =>
    rw [← ih]
    clear ih q
    induction p with
    | nil => simp [primero];grind
    | cons e p hp => simp only [List.cons_append,primero,hp]

theorem contiene_reducida (r : Reduce s t) (i : Actor) :
    tiene i s=tiene i t := by
  induction r with
  | quieto => rfl
  | unir p x a b u _ ih => rw [← ih];simp [tiene]

theorem representa_dos (r : Representa s t) (i j : Actor) :
    primero i j s=primero i j t ∧ tiene i s=tiene i t ∧ tiene j s=tiene j t := by
  induction r with
  | fin => exact ⟨rfl,rfl,rfl⟩
  | paso _ _ ih =>
    obtain ⟨e,f,g⟩ := ih
    unfold tiene at *
    simp [primero,e,f,g]

theorem tiene_original (h : tiene k (observar i j s)) : tiene k s := by
  obtain ⟨a,ha,v⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨_,(List.mem_filter.mp ha).1,v⟩

theorem vista_inicio {w : List Nat} (u : vista i j w s) :
    primero i j s = i ∧ tiene i s ∧ tiene j s := by
  obtain ⟨l,t,q,r,a,v⟩ := u
  obtain ⟨e,f,g⟩ := representa_dos r i j
  rw [quitar_otro s i j,primera_reducida q,e]
  refine ⟨?_,tiene_original (i:=i) (j:=j) ?_,tiene_original (i:=i) (j:=j) ?_⟩
  · cases t with
    | nil => simp at v
    | cons p t =>
      have z : p.1=i := a 0 (by simp)
      simp [primero,z]
  · rw [contiene_reducida q,f]
    exact List.any_eq_true.mpr ⟨_,List.getElem_mem (show 0<t.length by
      have h:=congrArg List.length v;simp at h;omega),by
      apply decide_eq_true
      exact a _ _⟩
  · rw [contiene_reducida q,g]
    have l : 1<t.length := by have h:=congrArg List.length v;simp at h;omega
    exact List.any_eq_true.mpr ⟨_,List.getElem_mem l,decide_eq_true (show t[1].1=j from a 1 l)⟩

theorem arranque {u v w : List Nat} (a : vista 0 1 u s) (b : vista 0 2 v s)
    (c : vista 1 2 w s) : Concuerda inicial s := by
  obtain ⟨e0,l0,l1⟩ := vista_inicio a
  obtain ⟨e1,_,l2⟩ := vista_inicio b
  have e2 := (vista_inicio c).1
  constructor
  · intro i
    have k : i=0 ∨ i=1 ∨ i=2 := by
      simp only [Fin.ext_iff]
      change i.val=0 ∨ i.val=1 ∨ i.val=2
      omega
    rcases k with rfl|rfl|rfl <;> first | exact l0.symm | exact l1.symm | exact l2.symm
  intro i j ij _ _
  have k : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) ∨
      (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) := by
    simp only [Ne,Fin.ext_iff] at ij ⊢
    change (i.val=0 ∧ j.val=1) ∨ (i.val=0 ∧ j.val=2) ∨ (i.val=1 ∧ j.val=2) ∨
      (i.val=1 ∧ j.val=0) ∨ (i.val=2 ∧ j.val=0) ∨ (i.val=2 ∧ j.val=1)
    omega
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e0.symm
  · exact e1.symm
  · exact e2.symm
  · rw [primero_sim];exact e0.symm
  · rw [primero_sim];exact e1.symm
  · rw [primero_sim];exact e2.symm

theorem de_lecturas {u v w : List Nat} (a : vista 0 1 u s) (b : vista 0 2 v s)
    (c : vista 1 2 w s) (h : cambios s) : total inicial (anotar s) :=
  recorrer (arranque a b c) h

theorem de_mezcla {u v w : List Nat} {D : Nat} (h : compatible u v w D) :
    ∃ s, total inicial (anotar s) ∧ cambios s ∧ Rango s ∧ vista 0 1 u s ∧
       vista 0 2 v s ∧ vista 1 2 w s ∧ costeTres u v w s ≤ D := by
  obtain ⟨s,k,r,a,b,c,t⟩ := h
  exact ⟨s,de_lecturas a b c k,k,r,a,b,c,t⟩

end Particion592.Prefijos
#print axioms Particion592.Prefijos.de_lecturas
#print axioms Particion592.Prefijos.de_mezcla
