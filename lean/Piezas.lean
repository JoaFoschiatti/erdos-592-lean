import Uniformes

/-!
# Varias piezas físicas con la misma señal privada

El número de casillas se puede mantener fijo aunque una señal se repita
en un número arbitrario de hijos.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo

variable {G M : Type} {L d : ℕ} {D : G → Adorno M}
  {Z : G → Banda} {C : Compatible G} {a b i : Actor} {f : Guion M}
  {p : Pista} {x y : List M} {s : Senal} {l t : List (Pieza M)}

def pista (l : List (Pieza M)) := l.flatMap Pieza.datos
def suyas (v : Pieza M → Option M) (l : List (Pieza M)) := l.flatMap (suyos ∘ v)
def previas (l : List (Pieza M)) := suyas Pieza.izq l
def siguientes (l : List (Pieza M)) := suyas Pieza.der l

@[simp] theorem pista_append (l t : List (Pieza M)) : pista (l++t)=pista l++pista t := by
  simp [pista]
@[simp] theorem previas_append (l t : List (Pieza M)) :
    previas (l++t)=previas l++previas t := by simp [previas,suyas]
@[simp] theorem siguientes_append (l t : List (Pieza M)) :
    siguientes (l++t)=siguientes l++siguientes t := by simp [siguientes,suyas]

def partes (d : Nat) (f : Guion M) (a b : Actor) (l : List (Pieza M)) :=
  ∀ z ∈ l, z.datos≠[] ∧ Interno d z.datos ∧
    coincide f z.izq (alturas a z.datos) ∧ coincide f z.der (alturas b z.datos)

theorem de_cortes (h : CortaEn d f a b p x y l) :
    p=pista l ∧ x=previas l ∧ y=siguientes l ∧ partes d f a b l := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl,by simp [partes]⟩
  | @cons p t u v x y l no g i j _ ih =>
    obtain ⟨rfl,rfl,rfl,k⟩ := ih
    refine ⟨rfl,?_,?_,?_⟩
    · cases u <;> rfl
    · cases v <;> rfl
    exact List.forall_mem_cons.mpr ⟨⟨no,g,i,j⟩,k⟩

theorem cuenta_pieza {o : Option M} (d : ℕ) (g : coincide f o (alturas a p)) :
    (fotos a p).length = (tiras d f (suyos o)).length := by
  rw [largo_fotos]
  cases o with
  | none => rw [show alturas a p=[] from g];rfl
  | some t =>
    obtain ⟨h,z⟩ := g
    rw [z]
    simp [suyos,tiras]

theorem cuenta_piezas (v : Pieza M → Option M) (d : ℕ)
    (h : ∀ z ∈ l, coincide f (v z) (alturas a z.datos)) :
    (fotos a (pista l)).length=(tiras d f (suyas v l)).length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨hz,u⟩ := List.forall_mem_cons.mp h
    change (fotos a (z.datos++pista l)).length =
      (tiras d f (suyos (v z)++suyas v l)).length
    rw [fotos_append,List.length_append,ih u,cuenta_pieza d hz]
    simp [tiras]

theorem tiene_tiras {s : List M} (h : (tiras d f s).length=0) : s=[] := by
  cases s with
  | nil => rfl
  | cons => rw [tiras_cons,List.length_cons] at h;contradiction

theorem fotos_uniformes {v : Pieza M → Option M}
    (h : ∀ z ∈ l, coincide f (v z) (alturas a z.datos))
    (eq : ∀ z ∈ pista l, z.2=s) (d : ℕ) :
    fotos a (pista l)=List.replicate (tiras d f (suyas v l)).length s := by
  rw [← cuenta_piezas v d h]
  have e : ∀ t ∈ fotos a (pista l), t=s := by
    intro t ht
    obtain ⟨⟨k,u⟩,_⟩ := fotos_mem.mp ht
    exact eq _ u
  generalize fotos a (pista l) = b at e ⊢
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨rfl,p⟩ := List.forall_mem_cons.mp e
    rw [List.length_cons,List.replicate_succ,← ih p]

theorem sin_fotos {v : Pieza M → Option M}
    (h : ∀ z ∈ l, coincide f (v z) (alturas a z.datos))
    (eq : ∀ z ∈ pista l, z.2=s) (no : s.evento.cede a=false) :
    fotos a (pista l)=[] ∧ suyas v l=[] := by
  have e : fotos a (pista l)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨⟨k,w⟩,u⟩ := fotos_mem.mp ht
    have z : t=s := eq _ w
    rw [z,no] at u
    contradiction
  have u := cuenta_piezas v 0 h
  exact ⟨e,tiene_tiras (u.symm.trans (List.length_eq_zero_iff.mpr e))⟩

theorem mono_casilla (un : Uniforme L f D Z) (v : Pieza M → Option M)
    (e : ∀ z ∈ l, coincide f (v z) (alturas a z.datos))
    (h : Serie i a b L (pista l)) (no : pista l≠[])
    (ah : s.evento.cede a=true) (bh : s.evento.cede b=false)
    (eq : ∀ z ∈ pista l, z.2=s) :
    ∃ g, Exclusiva i a b (Z g) ∧ Z g ⊆ huella a (pista l) ∧
      lee D [varias g] (suyas v l) (fotos a (pista l)) := by
  obtain ⟨k,t⟩ := primera_mem no
  have z : inicial (pista l)=s := eq _ t
  rw [z] at t
  obtain ⟨_,lt,act,fin,_⟩ := h.1 _ t
  obtain ⟨g,q,r⟩ := un ⟨s,lt⟩
  have m : s ∈ fotos a (pista l) := fotos_mem.mpr ⟨⟨k,t⟩,ah⟩
  refine ⟨g,?_,?_,?_⟩
  · intro w hw
    have same : w=s := q hw
    rw [same]
    exact ⟨act,fin,ah,bh⟩
  · intro w hw
    have same : w=s := q hw
    exact same.symm ▸ m
  have nz : suyas v l≠[] := by
    intro n
    have c := cuenta_piezas v 0 e
    rw [n] at c
    have nil := List.length_eq_zero_iff.mp c
    rw [nil] at m
    contradiction
  rw [fotos_uniformes e eq 0]
  exact todo_privado r _ nz

theorem juntas_uniformes (un : Uniforme L f D Z) (g : partes d f a b l)
    (h : Serie i a b L (pista l)) (no : pista l ≠ [])
    (q : Solo a b s) (eq : ∀ z ∈ pista l, z.2=s) :
    ∃ t w, Reune D Z C i a b (pista l) (previas l) (siguientes l) [t] [w] := by
  have x := fun z hz => (g z hz).2.2.1
  have y := fun z hz => (g z hz).2.2.2
  rcases q with ⟨ca,cb⟩|⟨ca,cb⟩
  · obtain ⟨a1,b1⟩ := sin_fotos (v:=Pieza.der) y eq cb
    obtain ⟨u,e,sub,le⟩ := mono_casilla un Pieza.izq x h no ca cb eq
    change siguientes l=[] at b1
    rw [b1]
    exact ⟨varias u,none,.izq e (precede_a_vacia _) .nil,le,
      ⟨[],rfl,rfl,a1⟩,sola_region sub,Set.empty_subset _⟩
  obtain ⟨a1,b1⟩ := sin_fotos (v:=Pieza.izq) x eq ca
  obtain ⟨u,e,sub,le⟩ := mono_casilla un Pieza.der y h.girar no cb ca eq
  change previas l=[] at b1
  rw [b1]
  exact ⟨none,varias u,.der e (precede_a_vacia _) .nil,
    ⟨[],rfl,rfl,a1⟩,le,Set.empty_subset _,sola_region sub⟩

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.juntas_uniformes
