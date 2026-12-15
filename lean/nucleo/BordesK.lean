import SaltosK

/-!
# Obligaciones al comienzo y al final de la cinta

Para cada sufijo se usan dos ternas, una por cada cuatro inicial que se
puede retirar. La segunda alternativa es igual a la primera cuando solo
hay una posibilidad de continuar.
-/
namespace Particion592.Nucleo
variable {A : Mundo} {n i o : Nat} {t a b r y : Nodo} {u : Terna}

def sinLetras (n : Nat) (t : Nodo) :=
  let f := t.clase n 0
  si n f (neg n (dig n 27 t.codigo)) &&
  donde n 28 f t.cuerpo 0 && donde n 28 f t.una 0 && donde n 28 f t.dos 0

theorem vacio_bien (hi : i<n) (p : t.normal n) (e : sinLetras n t)
    (f : (t.filaDe n i).tipo=0) :
    let x := t.filaDe n i
    x.oferta.corta=false ∧ x.cuerpo=0 ∧ x.una=0 ∧ x.dos=0 := by
  simp only [sinLetras,Bool.and_eq_true] at e
  obtain ⟨⟨⟨d,g⟩,h⟩,k⟩ := e
  have j := (clase_fila hi t 0).mpr f
  have z : fila n i 0<2^28 := by rw [leer_cero hi];decide
  have u := cabe_nodo p hi
  have l := lee_si hi d j
  rw [lee_neg hi,lee_dig hi,Bool.not_eq_true'] at l
  exact ⟨l,(lee_donde28 hi g j u.cuerpo z).trans (leer_cero hi),
    (lee_donde28 hi h j u.una z).trans (leer_cero hi),
    (lee_donde28 hi k j u.dos z).trans (leer_cero hi)⟩

def Nodo.alternativa (n f : Nat) (r s : Nodo) : Nodo :=
  ⟨elige n f r.codigo s.codigo,elige n f r.cuerpo s.cuerpo,
    elige n f r.una s.una,elige n f r.dos s.dos⟩

theorem lee_alternativa (hi : i<n) (p : CabeNodo (a.filaDe n i))
    (q : CabeNodo (b.filaDe n i)) (g : Nat) :
    (Nodo.alternativa n g a b).filaDe n i =
      if g.testBit i then a.filaDe n i else b.filaDe n i := by
  unfold Nodo.alternativa
  simp only [Nodo.filaDe] at p q ⊢
  rw [lee_elige hi g p.codigo q.codigo,lee_elige hi g p.cuerpo q.cuerpo,
    lee_elige hi g p.una q.una,lee_elige hi g p.dos q.dos]
  split <;> rfl

def saltoFinal (n : Nat) (t : Nodo) :=
  dig n 8 t.codigo &&& neg n (dig n 11 t.codigo)

theorem lee_saltoFinal (hi : i<n) (t : Nodo) :
    (saltoFinal n t).testBit i=(t.filaDe n i).vuelta.cierra := by
  rw [saltoFinal,Nat.testBit_and,lee_neg hi,lee_dig hi,lee_dig hi]
  rfl

def formula (n x y z : Nat) : Terna := ⟨neg n x,y,z⟩

def tramo (N n o : Nat) (u v : Terna) :=
  o+n≤N && corte N 28 u.a==u.a && corte N 28 u.b==u.b && corte N 28 u.c==u.c &&
  franja N n o 28 u.a==v.a && franja N n o 28 u.b==v.b && franja N n o 28 u.c==v.c

theorem lee_tramo {v : Terna} (hi : i<n) (p : Correctas A u)
    (e : tramo A.n n o u v) :
    Union A (fila n i v.a) (fila n i v.b) (fila n i v.c) := by
  simp only [tramo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨h,l⟩,m⟩,r⟩,x⟩,y⟩,z⟩ := e
  have k : o+i<A.n := by omega
  rw [← x,← y,← z,lee_franja hi k,lee_franja hi k,lee_franja hi k,
    Nat.mod_eq_of_lt (ancho_columna k l),Nat.mod_eq_of_lt (ancho_columna k m),
    Nat.mod_eq_of_lt (ancho_columna k r)]
  exact p _ k

theorem lee_formula {x y z : Nat} (hi : i<n) (p : Correctas A u)
    (e : tramo A.n n o u (formula n x y z)) :
    Union A (negado (fila n i x)) (fila n i y) (fila n i z) := by
  have f := lee_tramo hi p e
  simp only [formula,neg,leer_xor hi,leer_llenas hi] at f
  exact f

def extremosBien (N n : Nat) (u : Terna) (t a b : Nodo) :=
  si n (neg n (t.clase n 0)) (neg n (dig n 26 t.codigo)) &&
  si n (dig n 27 t.codigo) (dig n 26 a.codigo ||| dig n 26 b.codigo) &&
  si n t.cuerpo (dig n 27 a.codigo ||| dig n 27 b.codigo) &&
  tramo N n 0 u (formula n t.una a.cuerpo b.cuerpo) &&
  tramo N n n u (formula n t.dos a.una b.una)

theorem extremos (hi : i<n) (p : Correctas A u) (e : extremosBien A.n n u t a b)
    (ne : (t.filaDe n i).tipo≠0) :
    Reparte A (t.filaDe n i).oferta (a.filaDe n i).oferta (b.filaDe n i).oferta := by
  simp only [extremosBien,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨x,y⟩,z⟩,r⟩,s⟩ := e
  refine ⟨?_,?_,?_,lee_formula hi p r,lee_formula hi p s⟩
  · have v : (neg n (t.clase n 0)).testBit i := by
      rw [lee_neg hi,Bool.not_eq_true']
      exact (Bool.not_eq_true _).mp (mt (clase_fila hi t 0).mp ne)
    have a := lee_si hi x v
    rw [lee_neg hi,lee_dig hi,Bool.not_eq_true'] at a
    exact a
  · intro f
    have a := lee_si hi y (by rw [lee_dig hi];exact f)
    rw [Nat.testBit_or,lee_dig hi,lee_dig hi,Bool.or_eq_true] at a
    exact a
  intro f
  change (fila n i t.cuerpo).testBit 0=true at f
  rw [un_digito hi] at f
  have a := lee_si hi z f
  rw [Nat.testBit_or,lee_dig hi,lee_dig hi,Bool.or_eq_true] at a
  exact a

def bordes (N n : Nat) (u : Terna) (t r y : Nodo) :=
  let a := Nodo.alternativa n (t.clase n 1) y r
  let b := Nodo.alternativa n (saltoFinal n t) y a
  extremosBien N n u t a b

theorem oferta_extremos (hi : i<n) (p : Correctas A u)
    (e : bordes A.n n u t r y) (v : r.normal n) (w : y.normal n) :
    let x := t.filaDe n i
    let z := (y.filaDe n i).oferta
    let d := (r.filaDe n i).oferta
    (x.tipo=1 → Reparte A x.oferta z z) ∧
    (x.tipo=2 → Reparte A x.oferta d (if x.vuelta.cierra then z else d)) := by
  let a := Nodo.alternativa n (t.clase n 1) y r
  have pr := cabe_nodo v hi
  have py := cabe_nodo w hi
  have ar : a.filaDe n i =
      if (t.filaDe n i).tipo=1 then y.filaDe n i else r.filaDe n i := by
    unfold a
    rw [lee_alternativa hi py pr]
    simp only [clase_fila hi]
  have pa : CabeNodo (a.filaDe n i) := by rw [ar];split <;> assumption
  have gr (ne : (t.filaDe n i).tipo≠0) := extremos hi p
    (show extremosBien A.n n u t a (Nodo.alternativa n (saltoFinal n t) y a) from e) ne
  constructor
  · intro h
    have s := gr (by omega)
    rw [lee_alternativa hi py pa,ar,ite_eq_left h,ite_self] at s
    exact s
  intro h
  have s := gr (by omega)
  rw [lee_alternativa hi py pa,ar,ite_eq_right (by omega : (t.filaDe n i).tipo≠1),
    lee_saltoFinal hi] at s
  split at s <;> simp_all

end Particion592.Nucleo
#print axioms Particion592.Nucleo.oferta_extremos
