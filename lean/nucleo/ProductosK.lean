import PasoTramoK

/-!
# Suficiencia de una tabla de productos de lenguajes

Se publican solamente las filas iniciales. La prueba admite cualquier
extensión del diccionario que conserve los dos bancos consultados.
-/
namespace Particion592.Nucleo

structure Origenes where
  cant : Nat
  datos : Terna
  control : Control

def Sirven (A : Mundo) (o : Origenes) :=
  ∀ i<o.cant, ∀ l, apunta o.control (campo o.datos.c i) l →
    Producto A (campo o.datos.a i::l) (campo o.datos.b i)

structure TablaProducto where
  b : Nat
  mascara : Nat
  t : Terna
  d : ParEtiquetas
  da : Red
  db : Red
  uno : Red
  dos : Red
  tres : Red
  lista : ParEtiquetas
  v : Terna
  completar : Red
  separador : Red
  inicio : Origenes

structure Probada (A : Mundo) (u : TablaProducto) : Prop where
  ancho : A.w=28
  fin : acaba A.n u.t
  publica : registro A.m u.inicio.cant u.t u.inicio.datos
  dir : indica A.m u.lista u.inicio.control
  enlaces : carga A.m u.lista u.t u.v u.completar
  p : buscar A u.b u.mascara u.t.a u.d.x u.da
  q : buscar A u.b u.mascara u.t.b u.d.y u.db
  letra1 : enLetra A u.t u.d 1 u.uno
  letra2 : enLetra A u.t u.d 2 u.dos
  letra3 : enLetra A u.t u.d 3 u.tres
  orden : porTres A u.t u.v u.d u.separador

variable {A M : Mundo} {u : TablaProducto}

theorem Probada.avance (e : Probada A u) (g : Coinciden A M u.b) :
    Progreso M u.inicio.control (Ubica M.n u.t) := by
  have w := g.ancho.trans e.ancho
  have p := buscado (g.busca e.p)
  have q := buscado (g.busca e.q)
  have r := e.publica
  simp only [registro,Bool.and_eq_true] at r
  have ht : pequena M.n u.t := by rw [g.tam];exact r.1.1.1.2
  have f : carga M.m u.lista u.t u.v u.completar := by rw [g.dig];exact e.enlaces
  have v := f
  simp only [carga,Bool.and_eq_true] at v
  have g3 : porTres M u.t u.v u.d u.separador := by
    simpa only [porTres,destino,g.tam,g.ancho] using e.orden
  have le (h : Nat) (s : Red) (v : enLetra A u.t u.d h s) : enLetra M u.t u.d h s := by
    simpa only [enLetra,propuesta,destino,g.tam,g.ancho] using v
  constructor
  · rintro _ _ _ ⟨i,hi,rfl,rfl,rfl⟩ h h1 h2 e0
    rcases show h=1 ∨ h=2 ∨ h=3 by omega with rfl|rfl|rfl
    · exact en_letra w ht p q hi (le 1 _ e.letra1) e0
    · exact en_letra w ht p q hi (le 2 _ e.letra2) e0
    exact en_letra w ht p q hi (le 3 _ e.letra3) e0
  · rintro _ _ ⟨i,hi,rfl,rfl,m⟩ a
    have z : acaba M.n u.t := by rw [g.tam];exact e.fin
    exact acaba_bien ht hi z a m
  rintro _ _ _ ⟨i,hi,rfl,rfl,rfl⟩ a pos b
  have e1 : indica M.m u.lista u.inicio.control := by rw [g.dig];exact e.dir
  obtain ⟨x,y⟩ := salida e1 f hi b
  have x1 : fila M.n i u.v.b=campo u.inicio.control.pred (fila M.n i u.t.c) := x
  have y1 : fila M.n i u.v.c=campo u.inicio.control.sig (fila M.n i u.t.c) := y
  rw [← x1,← y1]
  exact con_tres w ht v.1.1 hi q g3 a pos

theorem Probada.correcta (e : Probada A u) (g : Coinciden A M u.b) (z : Muerto M) :
    Sirven M u.inicio := by
  intro i hi l y
  have t := registrado e.publica hi
  rw [← g.dig] at t
  exact (e.avance g).producto z t y

end Particion592.Nucleo
#print axioms Particion592.Nucleo.Probada.correcta
