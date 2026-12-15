import MallaK

/-!
# Simetría de las palabras anotada en los bancos

La primera porción de las matrices contiene un origen por lengua.
Los rótulos pueden repetirse de una matriz a otra.
-/
namespace Particion592.Nucleo

def tresVeces (f : Nat → Bool) := f 1 && f 2 && f 3
theorem para_tres {f : Nat → Bool} (e : tresVeces f) {a : Nat} (lo : 1≤a) (hi : a≤3) :
    f a := by
  simp only [tresVeces,Bool.and_eq_true] at e
  rcases show a=1 ∨ a=2 ∨ a=3 by omega with rfl|rfl|rfl
  · exact e.1.1
  · exact e.1.2
  exact e.2

def cumpleCero (n : Nat) (X : Coordenadas) (v : Nat) :=
  corte n 28 X.pred == X.pred && si n X.frente (neg n (X.pred ^^^ v))

def sincronas (d e : TernaE) :=
  tresVeces fun i =>
    (d.caso i).valor==(e.caso i).valor &&
    tresVeces fun j => (d.caso i).cruces.vez j==(e.caso j).cruces.vez i

structure Movimientos (A : Mundo) (b mascara : Nat) (X Y : Coordenadas)
    (v : Nat) (d : TernaE) : Prop where
  base : cumpleCero A.n X v
  tabla : buscar A b mascara X.pred X.bruto X.direcciones
  u : verificarArco A X Y v 1 d.a
  t : verificarArco A X Y v 2 d.b
  s : verificarArco A X Y v 3 d.c

variable {A M : Mundo} {n i j v b mask : Nat} {d e : TernaE} {X Y : Coordenadas}

theorem Movimientos.paso (p : Movimientos A b mask X Y v d) (h : Coinciden A M b)
    (hm : A.m≤20) (hw : A.w=28) (hi : i<M.n) (lj : 1≤j) (hj : j≤3) :
    Arco M X Y v j i (d.caso j) := by
  have q : verificarArco A X Y v j (d.caso j) := by
    rcases show j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl
    · exact p.u
    · exact p.t
    exact p.s
  have a := eq_of_beq (Bool.and_eq_true_iff.mp p.base).1
  exact arco_bien hi (by rwa [h.dig]) (h.ancho.trans hw)
    (by rw [h.tam];exact a) (buscado (h.busca p.tabla))
    (by simpa only [verificarArco,destino,h.tam,h.dig,h.ancho] using q)

theorem Movimientos.valido (p : Movimientos A b mask X Y v d) (h : Coinciden A M b)
    (hm : A.m≤20) (hw : A.w=28) :
    EjeValido M M.n v.testBit (X.eje M.n) := by
  constructor
  · intro i hi f
    have e : si M.n X.frente (neg M.n (X.pred ^^^ v)) := by
      rw [h.tam];exact (Bool.and_eq_true_iff.mp p.base).2
    have g := lee_si hi e (show X.frente.testBit i from f)
    rw [lee_neg hi,Nat.testBit_xor] at g
    change (fila M.n i X.pred).testBit 0=v.testBit i
    rw [un_digito hi]
    simpa using g
  · exact fun _ hi _ l u => (p.paso h hm hw hi l u).rango
  · exact fun _ hi _ l u => (p.paso h hm hw hi l u).act
  exact fun _ hi _ l u => (p.paso h hm hw hi l u).inicio

theorem malla (p : Movimientos A b mask X Y v d) (q : Movimientos A b mask Y X v e)
    (h : Coinciden A M b) (hm : A.m≤20) (hw : A.w=28) (g : sincronas d e) :
    Matriz M M.n v.testBit (X.eje M.n) (Y.eje M.n) := by
  refine ⟨p.valido h hm hw,q.valido h hm hw,?_,?_⟩
  · intro i hi a la ha
    have t := Bool.and_eq_true_iff.mp (para_tres g la ha)
    rw [(p.paso h hm hw hi la ha).dato,(q.paso h hm hw hi la ha).dato,eq_of_beq t.1]
  intro i hi a la ha f lf hf
  have t := Bool.and_eq_true_iff.mp (para_tres g la ha)
  have z := eq_of_beq (para_tres t.2 lf hf)
  rw [(p.paso h hm hw hi la ha).pasos,(q.paso h hm hw hi lf hf).pasos,
    puntero,puntero,z]

def muestraE (A : Mundo) (X Y : Coordenadas) (E : Espejos) :=
  E.cant ≤ A.n && ordenado A.m 5 &&
    corte 1 E.cant (X.frente &&& Y.frente)==llenas 1 E.cant &&
    empaquetaFilas A.m E.cant X.pred == E.der && empaquetaFilas A.m E.cant Y.pred == E.izq

theorem posiciones {E : Espejos} (f : muestraE A X Y E) (p : cumpleCero A.n X v)
    (q : cumpleCero A.n Y v) (h : i<E.cant) :
    i<A.n ∧ X.frente.testBit i ∧ Y.frente.testBit i ∧
    campo E.der i=fila A.n i X.pred ∧ campo E.izq i=fila A.n i Y.pred := by
  simp only [muestraE,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at f
  obtain ⟨⟨⟨⟨u,s⟩,z⟩,a⟩,c⟩ := f
  have g := congrArg (fun x : Nat => x.testBit i) z
  simp [corte,llenas,h,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] at g
  have hi := Nat.lt_of_lt_of_le h u
  refine ⟨hi,g.1,g.2,?_,?_⟩
  · exact (del_prefijo s u h a).trans (Nat.mod_eq_of_lt (Nat.lt_trans (ancho_columna hi
      (eq_of_beq (Bool.and_eq_true_iff.mp p).1)) (by decide : 2^28<2^32)))
  exact (del_prefijo s u h c).trans (Nat.mod_eq_of_lt (Nat.lt_trans (ancho_columna hi
    (eq_of_beq (Bool.and_eq_true_iff.mp q).1)) (by decide : 2^28<2^32)))

theorem espejos_correctos {E : Espejos}
    (p : Movimientos A b mask X Y v d) (q : Movimientos A b mask Y X v e)
    (h : Coinciden A M b) (hm : A.m≤20) (hw : A.w=28) (g : sincronas d e)
    (f : muestraE A X Y E) : E.fiel M := by
  intro i hi w hw1 a
  obtain ⟨le,x,y,r,t⟩ := posiciones f p.base q.base hi
  rw [r] at a
  rw [t]
  rw [← h.tam] at le a ⊢
  exact ((malla p q h hm hw g).opuestos le x y hw1).symm.trans a

end Particion592.Nucleo
#print axioms Particion592.Nucleo.espejos_correctos
