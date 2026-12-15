import ReducirAlturas

/-!
# La lectura interior con al menos dos marcas del primer actor

Las separaciones del menor ocupan las posiciones impares de la palabra.
Las del mayor ocupan las pares. El primer tramo y la terminación de
cada actor quedan fuera de la palabra.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo Prefijos

def trenza : List Nat → List Nat → List Nat
  | [],_ => []
  | x::_,[] => [x]
  | x::l,y::t => x::y::trenza l t

def Ternaria (w : List Nat) := ∀ k ∈ w, 1 ≤ k ∧ k ≤ 3

/-- Esta es la premisa comprobada por los certificados externos. -/
def Cobertura (D : ℕ) := ∀ w : List Nat, Ternaria w →
  w.length%2=1 → Certificados.Cubierta D w

variable {x y : List Nat} {a b : Forma3} {D : Nat} {s : Diario} {i j : Actor}

theorem trenza_terna (h : Ternaria x) (q : Ternaria y) : Ternaria (trenza x y) := by
  induction x generalizing y with
  | nil => simp [trenza,Ternaria]
  | cons u x ih =>
    obtain ⟨p,g⟩ := List.forall_mem_cons.mp h
    cases y with
    | nil => exact List.forall_mem_cons.mpr ⟨p,by simp⟩
    | cons v y =>
      obtain ⟨r,t⟩ := List.forall_mem_cons.mp q
      exact List.forall_mem_cons.mpr ⟨p,List.forall_mem_cons.mpr ⟨r,ih g t⟩⟩

theorem trenza_impar (h : x.length=y.length+1) : (trenza x y).length%2=1 := by
  induction x generalizing y with
  | nil => simp at h
  | cons u x ih =>
    cases y with
    | nil => rfl
    | cons v y =>
      have t := ih (Nat.succ.inj h)
      rw [trenza,List.length_cons,List.length_cons]
      omega

theorem trenza_cortes (h : x.length=y.length+1) :
    cortesPar (trenza x y ++ [4,4])=(x++[4],y++[4]) := by
  induction x generalizing y with
  | nil => simp at h
  | cons u x ih =>
    cases y with
    | nil =>
      have q : x=[] := List.length_eq_zero_iff.mp (Nat.succ.inj h)
      subst x;rfl
    | cons v y =>
      have t := ih (Nat.succ.inj h)
      simp only [trenza,List.cons_append,cortesPar,t]

theorem trenza_pareja (h : x.length=y.length+1) :
    cortesPar ([4,4]++trenza x y++[4,4])=(4::(x++[4]),4::(y++[4])) := by
  have t := trenza_cortes h
  simp only [List.cons_append,List.nil_append,cortesPar,t]

def recorreForma (s : Diario) (x : Forma) (i j : Actor) :=
  coincide guia3 x (medidas i (observar i j s)).dropLast

theorem trenza_de_vista (v : Reflejo.vista i j (trenza (guia3 a) (guia3 b)) s)
    (ne : i≠j) (h : (guia3 a).length=(guia3 b).length+1) :
    recorreForma s (some a) i j ∧ recorreForma s (some b) j i := by
  have t := leer_vista v ne
  rw [trenza_pareja h] at t
  unfold recorreForma
  rw [observar_sim s j i]
  exact ⟨t.1.interior,t.2.interior⟩

theorem de_tres_pares {x y : Forma}
    (u : recorreForma s x 0 1 ∧ recorreForma s y 1 0)
    (v : recorreForma s x 0 2 ∧ recorreForma s y 2 0)
    (w : recorreForma s x 1 2 ∧ recorreForma s y 2 1) (i j : Actor) (ne : i≠j) :
    recorreForma s (elegido x y i j) i j := by
  rcases tres i with rfl|rfl|rfl <;> rcases tres j with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | exact u.1 | exact u.2 | exact v.1 | exact v.2 |
      exact w.1 | exact w.2

theorem cifras (a : Forma3) : Ternaria (guia3 a) :=
  fun k h => ⟨(entre3 a k h).1,Nat.le_of_lt_succ (entre3 a k h).2⟩

theorem interior (z : Cobertura D) (h : (guia3 a).length=(guia3 b).length+1) :
    ∃ s, Material D (some a) (some b) s := by
  have t := trenza_impar h
  obtain ⟨_,k⟩ := (z _ (trenza_terna (cifras a) (cifras b)) t).perfil
  obtain ⟨s,_,c,r,v1,v2,v3,le⟩ := ejecucion_de_tres (fusion t t t k k k)
  refine ⟨s,Prefijos.arranque v1 v2 v3,c,r,le,?_⟩
  exact de_tres_pares (trenza_de_vista v1 (by decide) h)
    (trenza_de_vista v2 (by decide) h) (trenza_de_vista v3 (by decide) h)

end Particion592.Interaccion.Arboles
#print Particion592.Interaccion.Arboles.Cobertura
#print axioms Particion592.Interaccion.Arboles.interior
