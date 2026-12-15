import EmpaqueK

/-!
# Permutación de las cifras de un índice

Intercambiar las posiciones a y b del índice permuta simultáneamente
los bits de un natural. Esta operación convierte tablas por columnas a
tablas por filas y viceversa.
-/
namespace Particion592.Nucleo
variable {a b k x i j m : Nat}

private theorem agrega (h : x.testBit a=false) : x ^^^ 2^a=x+2^a := by
  induction a generalizing x with
  | zero =>
    have e := Nat.xor_div_two (a:=x) (b:=1)
    have t := Nat.mod_two_eq_one_iff_testBit_zero (x:=x ^^^ 1)
    rw [Nat.testBit_xor,h] at t
    have g := t.mpr rfl
    have u : (x ^^^ 1)/2 = x/2 := by simpa using e
    simp [Nat.testBit_zero] at h
    rw [Nat.pow_zero]
    omega
  | succ a ih =>
    rw [Nat.testBit_add_one] at h
    have p : 2^(a+1)/2=2^a := by rw [Nat.pow_succ];omega
    have q : 2^(a+1)%2=0 := by rw [Nat.pow_succ];omega
    have e := Nat.xor_div_two (a:=x) (b:=2^(a+1))
    rw [p,ih h] at e
    have r : (x ^^^ 2^(a+1))%2=x%2 ^^^ (2^(a+1)%2) :=
      Nat.xor_mod_two_pow (n:=1)
    rw [q,Nat.xor_zero] at r
    rw [Nat.pow_succ] at *
    omega

private theorem quita (h : x.testBit a=true) : (x ^^^ 2^a)+2^a=x := by
  have q : (x ^^^ 2^a).testBit a=false := by
    simp [h]
  rw [← agrega q,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

def perm (a b k : Nat) := if k=a then b else if k=b then a else k

def cambia (a b x : Nat) :=
  if x.testBit a=x.testBit b then x else (x ^^^ 2^a) ^^^ 2^b

theorem cambio_dato (x k : Nat) (hab : a<b) :
    (cambia a b x).testBit k=x.testBit (perm a b k) := by
  unfold cambia
  split
  · next e =>
    unfold perm
    split <;> first | subst k; simp [e] | split <;> first | subst k; simp [e] | rfl
  · next e =>
    have ne : a≠b := by omega
    simp only [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases t : k=a
    · subst k
      simp only [perm,ite_true,decide_true,Ne.symm ne,decide_false]
      cases u : x.testBit a <;> cases v : x.testBit b <;> simp_all
    by_cases u : k=b
    · subst k
      simp only [perm,ne,ite_true,t,ite_false,decide_true,decide_false]
      cases u : x.testBit a <;> cases v : x.testBit b <;> simp_all
    simp [perm,t,u,Ne.symm t,Ne.symm u]

theorem cambio_rango (hi : i<tam m) (hab : a<b) (hb : b<m) : cambia a b i<tam m := by
  rw [tam_eq] at *
  unfold cambia
  split
  · exact hi
  apply Nat.xor_lt_two_pow
  · exact Nat.xor_lt_two_pow hi (Nat.pow_lt_pow_right (by decide) (by omega))
  exact Nat.pow_lt_pow_right (by decide) hb

def intercambio (m a b x : Nat) :=
  let lo := patron m a
  let alto := patron m b
  let d := tam b - tam a
  opcion (lo ^^^ alto) (opcion lo (x >>> d) (x <<< d)) x

theorem intercambio_bit (x : Nat) (hi : i<tam m) (hab : a<b) (hb : b<m) :
    (intercambio m a b x).testBit i = x.testBit (cambia a b i) := by
  have inc := Nat.pow_lt_pow_right (by decide : 1<2) hab
  have op := bit_patron hi (Nat.lt_trans hab hb)
  have qa : (i ^^^ 2^a).testBit b=i.testBit b := by
    simp [show a≠b by omega]
  simp only [intercambio,opcion_cifra,Nat.testBit_xor,op,bit_patron hi hb,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft,cambia,tam_eq]
  by_cases h : i.testBit a=i.testBit b
  · simp [h]
  cases ha : i.testBit a
  · have c : i.testBit b=true := by cases e : i.testBit b <;> simp_all
    have s := agrega ha
    have t := quita (qa.trans c)
    have u := Nat.ge_two_pow_of_testBit c
    have v : (i ^^^ 2^a ^^^ 2^b) = i-(2^b-2^a) := by omega
    simp [c,v,show i≥2^b-2^a by omega]
  have c : i.testBit b=false := by cases e : i.testBit b <;> simp_all
  have u := quita ha
  have v := agrega (qa.trans c)
  have z : (i ^^^ 2^a ^^^ 2^b)=2^b-2^a+i := by omega
  simp [c,z]

end Particion592.Nucleo
#print axioms Particion592.Nucleo.intercambio_bit
