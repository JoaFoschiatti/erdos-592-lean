import Piezas

/-!
# A lo sumo dos casillas por cada hora disponible

Se corta la lista de hijos en las series maximales de igual índice.
La segunda casilla de cada hora permite que un hijo empiece a esa
hora y termine en una posterior.
-/
noncomputable section
namespace Particion592.Interaccion.Arboles
open Reflejo

variable {G M : Type} {L d : ℕ} {D : G → Adorno M}
  {Z : G → Banda} {C : Compatible G} {a b i : Actor} {f : Guion M}
  {p : Pista} {l t : List (Pieza M)} {x y : Pieza M}

theorem en_pista (h : x ∈ l) : x.datos ⊆ pista l :=
  fun _ u => List.mem_flatMap.mpr ⟨x,h,u⟩

theorem partes.sub {s : List (Pieza M)} (h : partes d f a b l) (v : s ⊆ l) :
    partes d f a b s := fun _ u => h _ (v u)

theorem anterior_datos (h : Anterior a b p (pista l)) (u : x ∈ l) :
    Anterior a b p x.datos := fun z hz t ht => h z hz t (en_pista u ht)

def llave (x : Pieza M) := indice x.datos

theorem numeros_ordenados (h : Serie i a b L (pista l)) (u : partes d f a b l) :
    l.Pairwise (fun x y => llave x ≤ llave y) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    change Serie i a b L (x.datos++pista l) at h
    obtain ⟨a1,b1,s⟩ := h.partir
    obtain ⟨hx,ut⟩ := List.forall_mem_cons.mp u
    exact List.pairwise_cons.mpr ⟨fun y hy => (anterior_datos s hy).numeros hx.1 (ut y hy).1 a1,
      ih b1 ut⟩

theorem mismo_indice (h : Serie i a b L (pista (x::l))) (u : partes d f a b (x::l))
    (uniforme : ∀ z ∈ l, llave z=llave x) (no : l ≠ []) :
    ∃ s, Solo a b s ∧ ∀ z ∈ pista (x::l), z.2=s := by
  change Serie i a b L (x.datos++pista l) at h
  obtain ⟨a1,_,s⟩ := h.partir
  obtain ⟨hx,ut⟩ := List.forall_mem_cons.mp u
  have e (y) (hy : y ∈ l) := (anterior_datos s hy).empate hx.1 (ut y hy).1 a1
    (uniforme y hy).symm
  obtain ⟨y,j⟩ := List.exists_mem_of_ne_nil l no
  obtain ⟨v,c,_⟩ := e y j
  refine ⟨_,v,?_⟩
  intro z hz
  obtain ⟨w,hw,t⟩ := List.mem_flatMap.mp hz
  rcases List.mem_cons.mp hw with rfl|q
  · exact c z t
  exact (e w q).2.2 z t

theorem segmento_inicial (l : List (Pieza M)) (k : Nat) :
    ∃ u v, l=u++v ∧ (∀ z ∈ u, llave z=k) ∧
      ∀ y t, v=y::t → llave y≠k := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x l ih =>
    by_cases h : llave x=k
    · obtain ⟨u,v,rfl,p,q⟩ := ih
      exact ⟨x::u,v,rfl,List.forall_mem_cons.mpr ⟨h,p⟩,q⟩
    refine ⟨[],x::l,rfl,by simp,?_⟩
    rintro _ _ eq
    rw [← (List.cons.inj eq).1]
    exact h

theorem una_casilla (un : Uniforme L f D Z) (des : Describe d L f D Z C)
    (h : Serie i a b L (pista (x::l))) (u : partes d f a b (x::l))
    (eq : ∀ z ∈ l, llave z=llave x) :
    ∃ t w, Reune D Z C i a b (pista (x::l)) (previas (x::l)) (siguientes (x::l)) [t] [w] := by
  obtain ⟨no,k,j,y⟩ := u x List.mem_cons_self
  by_cases z : l=[]
  · subst l
    simp only [pista,previas,siguientes,suyas,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,Function.comp_apply] at h ⊢
    exact una_pieza des no h k j y
  obtain ⟨s,w,r⟩ := mismo_indice h u eq z
  have nz : pista (x::l)≠[] := by
    change x.datos++pista l ≠ []
    simp [no]
  exact juntas_uniformes un u h nz w r

theorem acotadas (un : Uniforme L f D Z) (des : Describe d L f D Z C)
    (h : Serie i a b L (pista l)) (u : partes d f a b l)
    (k : Nat) (prev : ∀ z ∈ l, k ≤ llave z) :
    ∃ v w, Reune D Z C i a b (pista l) (previas l) (siguientes l) v w ∧ v.length ≤ 2*L-k := by
  induction l using (measure (fun l : List (Pieza M) => l.length)).wf.induction generalizing k with
  | h l ih =>
    cases l with
    | nil => exact ⟨[],[],.cero,Nat.zero_le _⟩
    | cons x l =>
      obtain ⟨v,w,rfl,eq,dif⟩ := segmento_inicial l (llave x)
      have kx := prev x List.mem_cons_self
      have lt : llave x < 2*L := by
        have e : Serie i a b L (x.datos++pista (v++w)) := h
        exact e.partir.1.acota (u x List.mem_cons_self).1
      change Serie i a b L (pista ((x::v)++w)) at h
      change partes d f a b ((x::v)++w) at u
      have orden := numeros_ordenados h u
      rw [pista_append] at h
      obtain ⟨q,s,z⟩ := h.partir
      have iz := u.sub (List.subset_append_left (x::v) w)
      have de := u.sub (List.subset_append_right (x::v) w)
      obtain ⟨t,r,c⟩ := una_casilla un des q iz eq
      have nuevo : ∀ y ∈ w, llave x + 1 ≤ llave y := by
        obtain ⟨_,m,ant⟩ := List.pairwise_append.mp orden
        cases w with
        | nil => simp
        | cons y w =>
          have ty : llave x < llave y :=
            Nat.lt_of_le_of_ne (ant _ List.mem_cons_self _ List.mem_cons_self)
              (Ne.symm (dif _ _ rfl))
          exact List.forall_mem_cons.mpr ⟨ty,fun j hj =>
            Nat.lt_of_lt_of_le ty ((List.pairwise_cons.mp m).1 j hj)⟩
      obtain ⟨t',r',u',le⟩ := ih w (by change w.length < (x::(v++w)).length;simp)
        s de (llave x+1) nuevo
      change ∃ v' w', Reune D Z C i a b (pista ((x::v)++w))
        (previas ((x::v)++w)) (siguientes ((x::v)++w)) v' w' ∧ _ 
      rw [pista_append,previas_append,siguientes_append]
      exact ⟨_,_,c.unir u' z,by simp;omega⟩

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.acotadas
