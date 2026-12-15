import Std

/-!
# Resolución con cláusulas codificadas por números naturales

Cada variable utiliza un par de bits. El de lugar par es el literal
positivo y el de lugar impar es el negativo. La operación de resolución
puede incluso usarse con un pivote ausente. En ese caso se añade el
literal y la conclusión sigue siendo válida.
-/
namespace Particion592.Nucleo
abbrev Verdad := Nat → Bool
abbrev Hipotesis := Verdad → Prop

def afirma (v : Verdad) (l : Nat) := v (l >>> 1) ^^ l.testBit 0
def disyuncion (v : Verdad) (c : Nat) := ∃ l, c.testBit l ∧ afirma v l
def Deducible (H : Hipotesis) (c : Nat) := ∀ v, H v → disyuncion v c

def resolver (i a b : Nat) := (a ^^^ (1 <<< (2*i))) ||| (b ^^^ (1 <<< (2*i+1)))

theorem resolucion (H : Hipotesis) (i a b : Nat)
    (g : Deducible H a) (h : Deducible H b) : Deducible H (resolver i a b) := by
  intro v hv
  obtain ⟨x,hx,ex⟩ := g _ hv
  obtain ⟨y,hy,ey⟩ := h _ hv
  by_cases p : 2*i=x
  · by_cases q : 2*i+1=y
    · subst x;subst y
      simp only [afirma,Nat.shiftRight_eq_div_pow,Nat.testBit_zero,Nat.pow_one] at ex ey
      rw [show (2*i)/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      cases t : v i <;> simp [t] at ex ey
    exact ⟨y,by simp [resolver,hy,Nat.one_shiftLeft,q],ey⟩
  exact ⟨x,by simp [resolver,hx,Nat.one_shiftLeft,p],ex⟩

theorem imposible {H : Hipotesis} (e : Deducible H 0) : ∀ v, H v → False := by
  intro v u
  obtain ⟨x,p,_⟩ := e v u
  simp at p

def mascara : List Nat → Nat
  | [] => 0
  | x::l => (1 <<< x) ||| mascara l

theorem en_mascara {x : Nat} {l : List Nat} (e : x∈l) : (mascara l).testBit x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp e with rfl|e
    · simp [mascara,Nat.one_shiftLeft]
    simp [mascara,ih e]

inductive Coleccion (α : Type) where
  | hoja (x : α)
  | rama (l r : Coleccion α)

namespace Coleccion
variable {α β : Type}

def map (f : α → β) : Coleccion α → Coleccion β
  | .hoja x => .hoja (f x)
  | .rama l r => .rama (l.map f) (r.map f)

def en : Coleccion α → Nat → α
  | .hoja x,_ => x
  | .rama l r,i => if i.testBit 0 then r.en (i >>> 1) else l.en (i >>> 1)

def todas (f : α → Bool) : Coleccion α → Bool
  | .hoja x => f x
  | .rama l r => l.todas f && r.todas f

theorem de_todas {g : α → Bool} {s : Coleccion α}
    (h : s.todas g) (i : Nat) : g (s.en i) := by
  induction s generalizing i with
  | hoja => exact h
  | rama l r a b =>
    rw [todas] at h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [en]
    split
    · exact b v _
    exact a u _

theorem en_map (f : α → β) (s : Coleccion α) (i : Nat) : (s.map f).en i=f (s.en i) := by
  induction s generalizing i with
  | hoja => rfl
  | rama l r a b => rw [map,en,en];split <;> simp_all

end Coleccion

abbrev Banco := Coleccion Nat
def Acredita (H : Hipotesis) (s : Banco) := ∀ i, Deducible H (s.en i)

theorem acreditar {H : Hipotesis} {l r : Banco} (a : Acredita H l) (b : Acredita H r) :
    Acredita H (.rama l r) := by
  intro i
  rw [Coleccion.en]
  split
  · exact b _
  exact a _

theorem tomar (H : Hipotesis) (s : Banco) (i : Nat) (h : Acredita H s) :
    Deducible H (s.en i) := h i

end Particion592.Nucleo
#print axioms Particion592.Nucleo.resolucion
