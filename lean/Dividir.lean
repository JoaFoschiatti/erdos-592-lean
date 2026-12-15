import Marcadores

/-!
# Cortar un registro físico en los hijos y reconocer sus dos proyecciones

El corte a nivel d abre un hijo con cada separación d. Los hijos no
vistos por una de las dos parejas desaparecen de su lista. Los demás
conservan exactamente las separaciones interiores de esa vista.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo

abbrev Guion (M : Type) := M → List Nat

def Entre {M : Type} (d : Nat) (f : Guion M) :=
  ∀ m, ∀ i ∈ f m, 1 ≤ i ∧ i<d

def tiras {M : Type} (d : Nat) (f : Guion M) (s : List M) :=
  s.flatMap (fun m => d::f m)

def escalones {M : Type} (d : Nat) (f : Guion M) (s : Grupo M) :=
  (tiras d f s.val).tail

def coincide {M : Type} (f : Guion M) : Option M → List Nat → Prop
  | none,l => l=[]
  | some x,l => ∃ h, l=h::f x

variable {M : Type} {d : Nat} {f : Guion M} {l r : Pista}
  {s : List M} {a : Actor} {x : Option M} {u v : List Nat}

theorem tiras_cons (d : Nat) (f : Guion M) (x : M) (s : List M) :
    tiras d f (x::s)=d::(f x ++ tiras d f s) := rfl

theorem tiras_cabeza (d : Nat) (f : Guion M) (s : Grupo M) :
    tiras d f s.val=d::escalones d f s := by
  obtain ⟨l,h⟩ := s
  cases l with
  | nil => contradiction
  | cons => rfl

theorem Entre.tiras_le (g : Entre d f) (pos : 0<d) (s : List M) :
    ∀ i ∈ tiras d f s, 1 ≤ i ∧ i≤d := by
  induction s with
  | nil => simp [tiras]
  | cons m s ih =>
    rw [tiras_cons]
    refine List.forall_mem_cons.mpr ⟨⟨pos,le_rfl⟩,?_⟩
    intro i h
    rcases List.mem_append.mp h with u|u
    · exact ⟨(g m _ u).1,(g m _ u).2.le⟩
    exact ih _ u

theorem Entre.piso (g : Entre d f) (pos : 0<d) : Entre (d+1) (escalones d f) := by
  intro m i h
  have e := g.tiras_le pos m.val
  rw [tiras_cabeza] at e
  exact (e _ (List.mem_cons_of_mem _ h)).imp_right Nat.lt_succ_of_le

theorem coincide_tiras (x : Option (Grupo M)) (l : List Nat) :
    coincide (escalones d f) x l ↔ fija d l=tiras d f (desplegar x) := by
  cases x with
  | none => exact fija_vacia.symm
  | some x =>
    rw [coincide,desplegar,tiras_cabeza]
    cases l <;> simp [fija]

theorem una_cabecera {u v w z : List Nat} (p : Menores d u) (q : Menores d w)
    (tv : fija d v=v) (tz : fija d z=z) (h : u++v=w++z) : u=w ∧ v=z := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨rfl,h⟩
    | cons x w =>
      have e : v=x::(w++z) := h
      rw [e] at tv
      have eq : d=x := (List.cons.inj tv).1
      have le := q _ List.mem_cons_self
      omega
  | cons a u ih =>
    cases w with
    | nil =>
      have e : z=a::(u++v) := h.symm
      rw [e] at tz
      have eq : d=a := (List.cons.inj tz).1
      have le := p _ List.mem_cons_self
      omega
    | cons b w =>
      obtain ⟨e,t⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := ih (List.forall_mem_cons.mp p).2 (List.forall_mem_cons.mp q).2 t
      exact ⟨by rw [e],rfl⟩

theorem separar_tiras (z : Entre d f) (h : Menores d u.tail)
    (e : fija d u ++ fija d v = tiras d f s) :
    ∃ x l, s=saltar x l ∧ coincide f x u ∧ fija d v = tiras d f l := by
  cases u with
  | nil => exact ⟨none,s,rfl,rfl,e⟩
  | cons a u =>
    cases s with
    | nil => contradiction
    | cons m s =>
      rw [tiras_cons] at e
      have k : fija d (tiras d f s)=tiras d f s := by cases s <;> rfl
      obtain ⟨r,w⟩ := una_cabecera h (w:=f m) (fun _ u => (z _ _ u).2)
        (fija_fija _ _ _) k (List.cons.inj e).2
      exact ⟨some m,s,rfl,⟨a,by rw [show u=f m from r]⟩,w⟩

theorem partir_alturas (z : Entre d f) (h : Interno d l) (q : Limite d r)
    (ap : Abre d r) (e : fija d (alturas a (l++r))=tiras d f s) :
    ∃ x t, s=saltar x t ∧ coincide f x (alturas a l) ∧ fija d (alturas a r)=tiras d f t := by
  rw [separar (fun v hv => (h v hv).le) q ap] at e
  exact separar_tiras z (internos _ h) e

theorem primer_corte (h : Limite d l) :
    ∃ p r, l=p++r ∧ (∀ z ∈ p, z.1<d) ∧ Limite d r ∧ Abre d r := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp,by simp [Limite],trivial⟩
  | cons z l ih =>
    have le := h _ List.mem_cons_self
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · exact ⟨[],z::l,rfl,by simp,h,eq⟩
    obtain ⟨p,r,rfl,b,m,t⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨z::p,r,rfl,List.forall_mem_cons.mpr ⟨lt,b⟩,m,t⟩

/-- La entrada de un solo hijo lleva a lo sumo una forma por vista. -/
structure Pieza (M : Type) where
  datos : Pista
  izq : Option M
  der : Option M

inductive CortaEn (d : Nat) (f : Guion M) (a b : Actor) :
    Pista → List M → List M → List (Pieza M) → Prop where
  | nil : CortaEn d f a b [] [] [] []
  | cons {p t : Pista} {x y : Option M} {u v : List M} {k : List (Pieza M)} :
    p≠[] → Interno d p → coincide f x (alturas a p) → coincide f y (alturas b p) →
    CortaEn d f a b t u v k →
    CortaEn d f a b (p++t) (saltar x u) (saltar y v) (⟨p,x,y⟩::k)

variable {b : Actor} {t : List M}

theorem cortar (z : Entre d f) (h : Interno (d+1) l)
    (e : fija d (alturas a l)=tiras d f s)
    (g : fija d (alturas b l)=tiras d f t) : ∃ u, CortaEn d f a b l s t u := by
  induction l using (measure (fun l : Pista => l.length)).wf.induction generalizing s t with
  | h l ih =>
    cases l with
    | nil =>
      have n : ∀ v : List M, []=tiras d f v → v=[] := by
        intro v e
        cases v with
        | nil => rfl
        | cons => contradiction
      rw [n s e,n t g]
      exact ⟨[],.nil⟩
    | cons x l =>
      obtain ⟨p,r,rfl,m,k,u⟩ := primer_corte (l:=l) (d:=d) (fun z hz => Nat.le_of_lt_succ (h z hz))
      have pe : Interno d (x::p) := m
      obtain ⟨v,w,rfl,t1,e1⟩ := partir_alturas (a:=a) z pe k u e
      obtain ⟨v',w',rfl,t2,e2⟩ := partir_alturas (a:=b) z pe k u g
      have sub : Interno (d+1) r := fun q hq => Nat.lt_succ_of_le (k _ (List.mem_of_mem_tail hq))
      obtain ⟨l',j⟩ := ih r (by change r.length < (x::(p++r)).length;simp) sub e1 e2
      exact ⟨_,.cons (by simp) pe t1 t2 j⟩

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.cortar
