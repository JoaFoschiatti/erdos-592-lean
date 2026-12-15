import LotesUnidosK

/-!
# De los perfiles de una columna a las listas de restas

En esta aplicación hay un único segmento, cuyo dominio es todo el
alfabeto ternario. Cada cláusula tiene un solo literal negativo. Las
ternas conducen una supuesta excepción a lo que queda después de cada
resta, hasta llegar al lenguaje vacío.
-/
namespace Particion592.Nucleo
open Verificador (Cubre)

def Logrado (A : Mundo) (q : Nat) :=
  ∀ w : List Nat, ternaria w → A.acepta q w → Cubre 15 w

def Cubiertas (A : Mundo) (v n : Nat) := ∀ i<n, Logrado A (campo v i)

def comprobarUnas (R : Cabecera) (B : Banco) (T : Lote) (c : Nat) :=
  R.cantidad==1 && campo R.bases 0==1 &&
  (List.range T.k).all (fun i =>
    B.en (campo c i) == 1 <<< (2*i+1) && R.act i == campo T.p.b i)

variable {R : Cabecera} {A : Mundo} {B : Banco} {T : Lote}
    {w : List Nat} {c i q l n y : Nat} {v : Verdad}

theorem unico (h : disyuncion v (1 <<< (2*i+1))) : v i=false := by
  obtain ⟨k,m,u⟩ := h
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at m
  subst k
  rw [afirma,Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,
    show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at u
  simpa using u

theorem todos_los_perfiles (z : Muerto A) (p : Acredita (Excepcion A R) B)
    (e : comprobarUnas R B T c) (hw : ternaria w) (no : ¬Cubre 15 w) :
    ∀ i<T.k, A.acepta (campo T.p.b i) w=false := by
  obtain ⟨f,a⟩ := Bool.and_eq_true_iff.mp e
  simp only [Bool.and_eq_true,beq_iff_eq] at f
  let U : Textos := fun _ => w
  have g : Admite A R U := by
    intro j hj
    have eq : j=0 := by omega
    subst j
    refine ⟨hw,?_⟩
    have e1 : A.acepta 1 w=true := by
      have e2 := complementario A 0 w
      rw [z w hw] at e2
      exact e2
    rw [f.2]
    exact e1
  have h : Contra R U := by
    unfold Contra concatenar
    rw [f.1]
    exact no
  have v : Excepcion A R (valores A R U) := ⟨U,g,h,rfl⟩
  intro i hi
  have t := List.all_eq_true.mp a i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,beq_iff_eq] at t
  have b := p (campo c i) _ v
  rw [t.1] at b
  rw [← t.2]
  exact unico b

def restar (T : Lote) : Nat → Nat → Nat → Bool
  | 0,_,q => q==0
  | l+1,i,q =>
      i<T.k && negado (campo T.p.a i)==q && restar T l (i+1) (campo T.p.c i)

theorem sin_resto (z : Muerto A) (a : Lote.vale A T)
    (g : ∀ i<T.k, A.acepta (campo T.p.b i) w=false) (hw : ternaria w)
    (e : restar T l i q) : A.acepta q w=false := by
  induction l generalizing i q with
  | zero =>
    have k : q=0 := eq_of_beq e
    rw [k];exact z _ hw
  | succ l ih =>
    rw [restar] at e
    obtain ⟨b,h⟩ := Bool.and_eq_true_iff.mp e
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at b
    have v := a i b.1 w hw
    apply (Bool.not_eq_true _).mp
    intro t
    rw [← b.2,complementario] at t
    unfold Vale at v
    rw [g i b.1,ih h] at v
    simp_all

def elimina (T : Lote) (r y n : Nat) :=
  (List.range n).all (fun i =>
    restar T (campo r (2*i+1)) (campo r (2*i)) (campo y i))

theorem directas (z : Muerto A) (p : Acredita (Excepcion A R) B)
    (a : Lote.vale A T) (e : comprobarUnas R B T c) {r : Nat} (f : elimina T r y n) :
    Cubiertas A y n := by
  intro i hi w hw h
  apply Classical.byContradiction
  intro no
  have k := todos_los_perfiles z p e hw no
  have g := List.all_eq_true.mp f i (List.mem_range.mpr hi)
  exact Bool.false_ne_true ((sin_resto z a k hw g).symm.trans h)

end Particion592.Nucleo
#print axioms Particion592.Nucleo.directas
