import LotesK

/-!
# Pruebas lógicas sobre máscaras de filas
-/
namespace Particion592.Nucleo

variable {n i x y z a b d j w k : Nat}

def neg (n x : Nat) := x ^^^ llenas n 1
def dig (n d x : Nat) := bajar n d x
def compararDos (n d x a : Nat) :=
  if a<4 then
    (if a.testBit 0 then dig n d x else neg n (dig n d x)) &&&
    (if a.testBit 1 then dig n (d+1) x else neg n (dig n (d+1) x))
  else 0

def debajo (n d x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => debajo n d x k ||| compararDos n d x k

def elige (n f x y : Nat) := corte n 28 (opcion (repetir n f 5) x y)

def si (n f p : Nat) := corte n 1 (f &&& p) == corte n 1 f

def donde (n w f x y : Nat) :=
  w≤32 && corte n w (opcion (repetir n f 5) x y) == corte n w y

theorem lee_neg (hi : i<n) (x : Nat) :
    (neg n x).testBit i= !(x.testBit i) := by
  simp [neg,llenas,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hi]

theorem lee_dig (hi : i<n) (d x : Nat) :
    (dig n d x).testBit i=(fila n i x).testBit d := by
  rw [dig,bajar,Nat.testBit_shiftRight,cifra hi]

theorem dos_cifras (h : a<4) :
    zona d 2 x=a ↔ (x.testBit d = a.testBit 0 ∧ x.testBit (d+1)=a.testBit 1) := by
  constructor
  · intro e
    have r (j : Nat) (u : j<2) := congrArg (fun a : Nat => a.testBit j) e
    have s := r 0 (by decide)
    have v := r 1 (by decide)
    simp only [zona,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show 0<2 by decide,
      show 1<2 by decide,decide_true,Bool.true_and,Nat.add_zero] at s v
    exact ⟨s,v⟩
  rintro ⟨p,q⟩
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [zona,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  rcases show j=0 ∨ j=1 ∨ 2≤j by omega with rfl|rfl|u
  · simpa using p
  · simpa using q
  have v := Nat.lt_of_lt_of_le (show a<2^2 from h) (Nat.pow_le_pow_right (by decide : 0<2) u)
  simp [Nat.testBit_lt_two_pow v,show ¬j<2 by omega]

theorem lee_compara (hi : i<n) (d x a : Nat) :
    (compararDos n d x a).testBit i=decide (zona d 2 (fila n i x)=a) := by
  unfold compararDos
  split
  · next h =>
    simp only [Nat.testBit_and,dos_cifras h]
    cases t : a.testBit 0 <;> cases s : a.testBit 1 <;>
      simp [lee_neg hi,lee_dig hi]
  have := tam_dos d (fila n i x)
  simp [show zona d 2 (fila n i x)≠a by omega]

theorem lee_debajo (hi : i<n) (d x k : Nat) :
    (debajo n d x k).testBit i=decide (zona d 2 (fila n i x)<k) := by
  induction k with
  | zero => simp [debajo]
  | succ k ih =>
    rw [debajo,Nat.testBit_or,ih,lee_compara hi]
    simp [show ∀ z : Nat, z<k+1 ↔ z<k ∨ z=k by intro z;omega]

theorem lee_elige (hi : i<n) (v : Nat) (hx : fila n i x < 2^28)
    (hy : fila n i y<2^28) :
    fila n i (elige n v x y) = if v.testBit i then fila n i x else fila n i y := by
  rw [elige,elegir_tramo hi (by decide : 28≤2^5),Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem lee_si (hi : i<n) (e : si n x y) (h : x.testBit i) : y.testBit i := by
  have k := congrArg (fun t : Nat => t.testBit i) (eq_of_beq
    (show corte n 1 (x &&& y) == corte n 1 x from e))
  simpa [corte,llenas,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hi,h] using k

theorem lee_donde (hi : i<n) (e : donde n w z x y) (h : z.testBit i) :
    fila n i x%2^w=fila n i y%2^w := by
  obtain ⟨c,a⟩ := Bool.and_eq_true_iff.mp e
  have k := mismo n i (eq_of_beq a)
  rw [elegir_tramo hi (show w≤2^5 from of_decide_eq_true c),ite_eq_left h,leer_corte hi] at k
  exact k

theorem lee_donde28 (hi : i<n) (e : donde n 28 z x y) (h : z.testBit i)
    (p : fila n i x<2^28) (q : fila n i y<2^28) :
    fila n i x=fila n i y := by
  simpa only [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q] using lee_donde hi e h

end Particion592.Nucleo
#print axioms Particion592.Nucleo.lee_debajo
