import Dividir

/-!
# Un marcador por tramo homogéneo privado

La primera hora de una pieza recibe dos posiciones posibles. La primera
se usa cuando todas sus horas son iguales. La otra es para una pieza
que llega hasta una hora posterior. Piezas con el mismo número solo
pueden contener repeticiones privadas de una misma señal.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo

def Solo (a b : Actor) (s : Senal) :=
  (s.evento.cede a=true ∧ s.evento.cede b=false) ∨
  (s.evento.cede a=false ∧ s.evento.cede b=true)

def Va (i a b : Actor) (L : Nat) (z : Punto) :=
  0 < z.1 ∧ z.2.tiempo < L ∧ z.2.evento.actor=i ∧ z.2.evento.finaliza=false ∧
    (z.2.evento.cede a=true ∨ z.2.evento.cede b=true)

def Orden (a b : Actor) (x y : Punto) :=
  x.2.tiempo < y.2.tiempo ∨ (x.2=y.2 ∧ Solo a b x.2)

def Serie (i a b : Actor) (L : Nat) (l : Pista) :=
  (∀ z ∈ l, Va i a b L z) ∧ l.Pairwise (Orden a b)

def Anterior (a b : Actor) (l r : Pista) := ∀ x ∈ l, ∀ y ∈ r, Orden a b x y

def huella (a : Actor) (l : Pista) : Banda := {s | s ∈ fotos a l}

variable {L : Nat} {i a b : Actor} {l r p : Pista} {s : Senal} {x y : Punto}

theorem Orden.le (e : Orden a b x y) : x.2.tiempo ≤ y.2.tiempo :=
  e.elim (fun h => h.le) fun h => (congrArg Senal.tiempo h.1).le

theorem Orden.igual (e : Orden a b x y) (t : x.2.tiempo=y.2.tiempo) :
    x.2=y.2 ∧ Solo a b x.2 := e.resolve_left fun h => h.ne t

theorem Solo.girar (h : Solo a b s) : Solo b a s :=
  h.elim (fun e => .inr e.symm) (fun e => .inl e.symm)

theorem Serie.girar (h : Serie i a b L l) : Serie i b a L l := by
  refine ⟨?_,h.2.imp ?_⟩
  · intro z hz
    obtain ⟨x,y,u,w,v⟩ := h.1 z hz
    exact ⟨x,y,u,w,v.symm⟩
  intro x y e
  exact e.imp_right fun t => ⟨t.1,t.2.girar⟩

theorem Serie.partir (h : Serie i a b L (l++r)) :
    Serie i a b L l ∧ Serie i a b L r ∧ Anterior a b l r := by
  obtain ⟨u,v,g⟩ := List.pairwise_append.mp h.2
  exact ⟨⟨fun _ e => h.1 _ (List.mem_append_left _ e),u⟩,
      ⟨fun _ e => h.1 _ (List.mem_append_right _ e),v⟩,g⟩

theorem Anterior.girar (e : Anterior a b l r) : Anterior b a l r :=
  fun x hx y hy => (e x hx y hy).imp_right (fun u => ⟨u.1,u.2.girar⟩)

theorem Anterior.estricto (e : Anterior a b l r) :
    Precede (huella a l) (huella b r) := by
  intro s hs t ht
  obtain ⟨⟨k,h⟩,u⟩ := fotos_mem.mp hs
  obtain ⟨⟨m,g⟩,v⟩ := fotos_mem.mp ht
  rcases e _ h _ g with z|⟨eq,d⟩
  · exact z
  change s=t at eq
  subst t
  rcases d with z|z
  · exact (Bool.false_ne_true (z.2.symm.trans v)).elim
  exact (Bool.false_ne_true (z.1.symm.trans u)).elim

theorem Serie.exclusiva (e : Serie i a b L l) (h : fotos b l=[]) :
    Exclusiva i a b (huella a l) := by
  intro s hs
  obtain ⟨⟨k,hk⟩,u⟩ := fotos_mem.mp hs
  obtain ⟨_,_,a1,b1,_⟩ := e.1 _ hk
  refine ⟨a1,b1,u,?_⟩
  cases z : s.evento.cede b with
  | false => rfl
  | true =>
    have w : s ∈ fotos b l := fotos_mem.mpr ⟨⟨_,hk⟩,z⟩
    rw [h] at w
    contradiction

theorem Serie.alguien (e : Serie i a b L l) (p : l≠[]) :
    ¬(fotos a l=[] ∧ fotos b l=[]) := by
  cases l with
  | nil => contradiction
  | cons z l =>
    rintro ⟨f,g⟩
    rcases (e.1 _ List.mem_cons_self).2.2.2.2 with h|h
    · have d : z.2 ∈ fotos a (z::l) := fotos_mem.mpr ⟨⟨z.1,List.mem_cons_self⟩,h⟩
      rw [f] at d;contradiction
    have d : z.2 ∈ fotos b (z::l) := fotos_mem.mpr ⟨⟨z.1,List.mem_cons_self⟩,h⟩
    rw [g] at d;contradiction

def inicial : Pista → Senal
  | [] => pausa
  | z::_ => z.2

def unica (l : Pista) := ∀ z ∈ l, (z : Punto).2.tiempo=(inicial l).tiempo

noncomputable def indice (l : Pista) : ℕ := by
  classical
  exact 2*(inicial l).tiempo + if unica l then 0 else 1

theorem primera_mem (h : l≠[]) : ∃ k, (k,inicial l) ∈ l := by
  cases l with
  | nil => contradiction
  | cons z l => exact ⟨z.1,List.mem_cons_self⟩

theorem Serie.primera (e : Serie i a b L l) (m : x ∈ l) :
    (inicial l).tiempo ≤ x.2.tiempo := by
  cases l with
  | nil => contradiction
  | cons z l =>
    rcases List.mem_cons.mp m with rfl|t
    · exact le_rfl
    exact ((List.pairwise_cons.mp e.2).1 x t).le

theorem Serie.acota (e : Serie i a b L l) (h : l≠[]) : indice l < 2*L := by
  classical
  obtain ⟨k,t⟩ := primera_mem h
  have lt : (inicial l).tiempo<L := (e.1 _ t).2.1
  unfold indice
  split <;> omega

theorem Anterior.numeros (h : l ≠ []) (g : r ≠ []) (e : Anterior a b l r)
    (u : Serie i a b L l) : indice l ≤ indice r := by
  classical
  obtain ⟨k,f⟩ := primera_mem h
  obtain ⟨m,t⟩ := primera_mem g
  have le : (inicial l).tiempo ≤ (inicial r).tiempo := (e _ f _ t).le
  unfold indice
  rcases Nat.eq_or_lt_of_le le with z|z
  · have p : unica l := fun x hx => le_antisymm ((e _ hx _ t).le.trans z.ge) (u.primera hx)
    rw [ite_eq_left p,z]
    omega
  split <;> split <;> omega

theorem Anterior.empate (h : l ≠ []) (g : r ≠ []) (e : Anterior a b l r)
    (u : Serie i a b L l) (eq : indice l=indice r) :
    Solo a b (inicial l) ∧ (∀ z ∈ l, z.2=inicial l) ∧ ∀ z ∈ r, z.2=inicial l := by
  classical
  obtain ⟨k,f⟩ := primera_mem h
  obtain ⟨m,t⟩ := primera_mem g
  unfold indice at eq
  have z : (inicial l).tiempo=(inicial r).tiempo := by
    split at eq <;> split at eq <;> omega
  have l1 : unica l := fun x hx => le_antisymm ((e _ hx _ t).le.trans z.ge) (u.primera hx)
  have l2 : unica r := by
    rw [ite_eq_left l1,z] at eq
    split at eq <;> first | assumption | omega
  have f1 : inicial l=inicial r ∧ Solo a b (inicial l) := (e _ f _ t).igual z
  refine ⟨f1.2,fun x hx => ?_,fun x hx => ?_⟩
  · exact ((e _ hx _ t).igual ((l1 _ hx).trans z)).1.trans f1.1.symm
  exact ((e _ f _ hx).igual (z.trans (l2 _ hx).symm)).1.symm

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.Anterior.empate
