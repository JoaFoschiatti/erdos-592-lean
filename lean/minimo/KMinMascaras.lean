import Std

/-!
# Máscaras para las tres coordenadas de la tabla

La lista de bits de una columna se expande en un cubo de lado N.
Solo se necesita la implicación desde el permiso hasta el bit de la
máscara. Los bits adicionales reforzarían la desigualdad que se comprueba.
-/
namespace Particion592.Reflejo.Minimo

def caja (N a b c : Nat) := a + N*b + N^2*c

def espaciado (g : Nat → Bool) (r : Nat) : Nat → Nat → Nat
  | 0,i => if g i then 1 else 0
  | k+1,i => espaciado g r k i ||| (espaciado g r k (i+2^k) <<< (r*2^k))

private theorem desplazado {x d i : Nat} (e : x.testBit i) :
    (x <<< d).testBit (d+i) := by
  simp [Nat.testBit_shiftLeft,e]

private theorem aqui {x y i : Nat} (e : x.testBit i) :
    (x ||| y).testBit i := by simp [e]

private theorem alla {x y i : Nat} (e : y.testBit i) :
    (x ||| y).testBit i := by simp [e]

theorem en_espaciado {g : Nat → Bool} {r k i j : Nat}
    (h : j<2^k) (e : g (i+j)) :
    (espaciado g r k i).testBit (r*j) := by
  induction k generalizing i j with
  | zero =>
    have eq : j=0 := by simpa using h
    subst j
    rw [Nat.add_zero] at e
    simp [espaciado,e]
  | succ k ih =>
    rw [espaciado]
    by_cases y : j<2^k
    · exact aqui (ih y e)
    apply alla
    have h1 : j-2^k<2^k := by rw [Nat.pow_succ] at h;omega
    have h2 : i+j=i+2^k+(j-2^k) := by omega
    rw [h2] at e
    have h3 : r*j=r*2^k+r*(j-2^k) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : 2^k≤j)]
    rw [h3]
    exact desplazado (ih h1 e)

def extender (x r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := (n+1)/2
    let u := extender x r k
    let v := u ||| (u <<< (r*k))
    if (n+1)%2=0 then v else v ||| (x <<< (r*(2*k)))
termination_by n => n
decreasing_by omega

theorem en_extender {x r i n j : Nat} (h : j<n) (e : x.testBit i) :
    (extender x r n).testBit (i+r*j) := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [extender]
      let k := (n+1)/2
      have le : k < n+1 := by unfold k; omega
      let u := extender x r k
      have a (g : j<2*k) : (u ||| (u <<< (r*k))).testBit (i+r*j) := by
        by_cases f : j<k
        · exact aqui (ih _ le f)
        have h1 : j-k<k := by omega
        have h2 : i+r*j=r*k+(i+r*(j-k)) := by
          rw [Nat.add_left_comm,← Nat.mul_add,Nat.add_sub_of_le (by omega : k≤j)]
        rw [h2]
        exact alla (desplazado (ih _ le h1))
      split
      · exact a (by unfold k;omega)
      by_cases f : j<2*k
      · exact aqui (a f)
      have z : j=2*k := by unfold k at *;omega
      rw [z,Nat.add_comm i]
      exact alla (desplazado e)

def planoX (g : Nat → Bool) (N t : Nat) :=
  extender (extender (espaciado g 1 t 0) N N) (N^2) N
def planoY (g : Nat → Bool) (N t : Nat) :=
  extender (extender (espaciado g N t 0) 1 N) (N^2) N
def planoZ (g : Nat → Bool) (N t : Nat) :=
  extender (extender (espaciado g (N^2) t 0) 1 N) N N

variable {g : Nat → Bool} {N a b c t : Nat}

theorem enX (h : N≤2^t) (ha : a<N) (hb : b<N) (hc : c<N) (e : g a) :
    (planoX g N t).testBit (caja N a b c) := by
  apply en_extender hc
  apply en_extender hb
  simpa only [Nat.one_mul] using en_espaciado (g:=g) (i:=0) (r:=1)
    (Nat.lt_of_lt_of_le ha h) (by simpa using e)

theorem enY (h : N≤2^t) (ha : a<N) (hb : b<N) (hc : c<N) (e : g b) :
    (planoY g N t).testBit (caja N a b c) := by
  have u := en_espaciado (g:=g) (i:=0) (r:=N)
    (Nat.lt_of_lt_of_le hb h) (by simpa using e)
  have v := en_extender (r:=1) ha u
  simpa only [planoY,caja,Nat.one_mul,Nat.add_comm (N*b) a] using en_extender (r:=N^2) hc v

theorem enZ (h : N≤2^t) (ha : a<N) (hb : b<N) (hc : c<N) (e : g c) :
    (planoZ g N t).testBit (caja N a b c) := by
  have u := en_espaciado (g:=g) (i:=0) (r:=N^2)
    (Nat.lt_of_lt_of_le hc h) (by simpa using e)
  have v := en_extender (r:=1) ha u
  simpa only [planoZ,caja,Nat.one_mul,Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    en_extender (r:=N) hb v

end Particion592.Reflejo.Minimo
#print axioms Particion592.Reflejo.Minimo.enZ
