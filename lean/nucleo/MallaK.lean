import EspejoK

/-!
# Lectura simultánea de una matriz de inversión

Cada fila de datos contiene un punto de la matriz, sus dos rótulos y
las tres direcciones de salida en cada eje. Los cruces comparan las
direcciones finales después de recorrer una arista de cada eje.
-/
namespace Particion592.Nucleo
variable {m n i j k x y u v z a b w : Nat} {t s : Terna}

def Terna.vez (x : Terna) (h : Nat) :=
  if h=1 then x.a else if h=2 then x.b else x.c

def puntero (n i : Nat) (t : Terna) (k : Nat) :=
  fila n i (t.vez k) % 2^20

def empacarMalla (n i q marca valor : Nat) (t : Terna) :=
  empaquetar n 20 i (empaquetar n 28 q (empaquetar n 1 marca (empaquetar n 1 valor
    (empaquetar n 20 t.a (empaquetar n 20 t.b (corte n 20 t.c))))))

theorem separar_campos (e : pareja w x y=pareja w u v) : x%2^w=u%2^w ∧ y=v := by
  have a := congrArg (fun s => s%2^w) e
  have b := congrArg (fun s => s >>> w) e
  rw [abajo,abajo] at a
  rw [arriba,arriba] at b
  exact ⟨a,b⟩

theorem bit_campo (hi : i<n) (hj : j<n) (e : fila n i x % 2^1=fila n j y % 2^1) :
    x.testBit i=y.testBit j := by
  have h := congrArg (fun q : Nat => q.testBit 0) e
  simpa only [Nat.testBit_mod_two_pow,un_digito hi,un_digito hj,
    show 0<1 by decide,decide_true,Bool.true_and] using h

theorem separar_malla {x y p q a b g h : Nat} (hi : i<n) (hj : j<n)
    (e : fila n i (empacarMalla n x p a g t)=fila n j (empacarMalla n y q b h s)) :
    fila n i x%2^20=fila n j y%2^20 ∧
    fila n i p%2^28=fila n j q%2^28 ∧
    a.testBit i=b.testBit j ∧ g.testBit i=h.testBit j ∧
    ∀ k, puntero n i t k=puntero n j s k := by
  simp only [empacarMalla,leer_empaque hi,leer_empaque hj,leer_corte hi,leer_corte hj] at e
  obtain ⟨p1,r⟩ := separar_campos e
  obtain ⟨p2,r⟩ := separar_campos r
  obtain ⟨p3,r⟩ := separar_campos r
  obtain ⟨p4,r⟩ := separar_campos r
  obtain ⟨p5,r⟩ := separar_campos r
  obtain ⟨p6,p7⟩ := separar_campos r
  refine ⟨p1,p2,bit_campo hi hj p3,bit_campo hi hj p4,?_⟩
  intro k
  simp only [puntero,Terna.vez]
  split <;> first | assumption | split <;> assumption

structure Coordenadas where
  pred : Nat
  frente : Nat
  avanza : Terna
  bruto : Nat
  direcciones : Red

def Coordenadas.eje (c : Coordenadas) (n : Nat) : Eje :=
  ⟨fun i => fila n i c.pred,fun i => c.frente.testBit i,fun i => puntero n i c.avanza⟩

structure PasoE where
  frente : Nat
  valor : Nat
  cruces : Terna
  red : Red

structure TernaE where
  a : PasoE
  b : PasoE
  c : PasoE

def TernaE.caso (t : TernaE) (k : Nat) :=
  if k=1 then t.a else if k=2 then t.b else t.c

def verificarArco (A : Mundo) (x y : Coordenadas) (v a : Nat) (s : PasoE) :=
  si A.n x.frente s.frente &&
    contiene A.n 110 (empacarMalla A.n (indices A.m) x.pred x.frente v y.avanza)
      (empacarMalla A.n (x.avanza.vez a) (destino A x.pred x.bruto a) s.frente s.valor s.cruces)
      s.red

structure Arco (A : Mundo) (x y : Coordenadas) (v a i : Nat) (s : PasoE) : Prop where
  rango : (x.eje A.n).ir i a<A.n
  act : (x.eje A.n).etiqueta ((x.eje A.n).ir i a)=A.salto ((x.eje A.n).etiqueta i) a
  inicio : (x.eje A.n).marca i → (x.eje A.n).marca ((x.eje A.n).ir i a)
  dato : v.testBit ((x.eje A.n).ir i a) = s.valor.testBit i
  pasos : ∀ k, (y.eje A.n).ir ((x.eje A.n).ir i a) k=puntero A.n i s.cruces k

variable {A : Mundo} {X Y : Coordenadas} {r : PasoE}

theorem arco_bien (hi : i<A.n) (m : A.m≤20) (w : A.w=28) (l : corte A.n 28 X.pred=X.pred)
    (p : Asociado A X.pred X.bruto)
    (e : verificarArco A X Y v a r) : Arco A X Y v a i r := by
  obtain ⟨b,h⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨j,hj,q⟩ := contiene_bien h i hi
  obtain ⟨t,d,g,u,k⟩ := separar_malla hi hj q
  have h20 := Nat.lt_of_lt_of_le (show j<2^A.m by rwa [← tam_eq])
    (Nat.pow_le_pow_right (by decide : 0<2) m)
  have id : (X.eje A.n).ir i a=j := by
    have f : fila A.n j (indices A.m)=j := leer_indices hj
    rw [f,Nat.mod_eq_of_lt h20] at t
    exact t
  rw [Nat.mod_eq_of_lt (cabe_destino w hi p a),Nat.mod_eq_of_lt (ancho_columna hj l),
    leer_destino p hi a] at d
  constructor
  · rw [id];exact hj
  · rw [id];exact d.symm
  · rw [id]
    intro z
    change X.frente.testBit j=true
    rw [← g]
    exact lee_si hi b z
  · rw [id];exact u.symm
  intro b
  rw [id]
  exact (k b).symm

end Particion592.Nucleo
#print axioms Particion592.Nucleo.arco_bien
