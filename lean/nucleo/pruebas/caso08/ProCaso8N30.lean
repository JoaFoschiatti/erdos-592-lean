import LeerEspejoK
import LocCaso8
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso8
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg30extra : Nat := tomaNumero% "datos/P8-30.extra"
noncomputable def pg30M : Mundo := presenta baseL 30 pg30extra

private noncomputable def pg30G : Grupo := tomaGrupo% "datos/P8-30.serie"
private theorem pg30Gf0 : pg30G.t.bien pg30M.n pg30M.w := by decide +kernel
private theorem pg30Gf1 : buscar pg30M pg30G.b pg30G.mascara pg30G.t.a pg30G.d.a pg30G.a := by decide +kernel
private theorem pg30Gf2 : buscar pg30M pg30G.b pg30G.mascara pg30G.t.b pg30G.d.b pg30G.l := by decide +kernel
private theorem pg30Gf3 : buscar pg30M pg30G.b pg30G.mascara pg30G.t.c pg30G.d.c pg30G.c := by decide +kernel
private theorem pg30Gf4 : enlaza pg30M pg30G.t pg30G.d 1 pg30G.u := by decide +kernel
private theorem pg30Gf5 : enlaza pg30M pg30G.t pg30G.d 2 pg30G.v := by decide +kernel
private theorem pg30Gf6 : enlaza pg30M pg30G.t pg30G.d 3 pg30G.w := by decide +kernel
private theorem reglaspg30G : Reglas pg30M pg30G :=
  ⟨pg30Gf0,pg30Gf1,pg30Gf2,pg30Gf3,pg30Gf4,pg30Gf5,pg30Gf6⟩

private noncomputable def pg30F : Placa := tomaPlaca% "datos/P8-30.placa"
private theorem pg30Ff0 : pg30F.normal := by decide +kernel
private theorem pg30Ff1 : sinLetras pg30F.n pg30F.nodos := by decide +kernel
private theorem pg30Ff2 : pg30F.giros := by decide +kernel
private theorem pg30Ff3 : seguidas pg30F.m pg30F.nodos pg30F.cola pg30F.reforzar := by decide +kernel
private theorem pg30Ff4 : presenteEn pg30F.n pg30F.nodos pg30F.pago pg30F.acierto := by decide +kernel
private theorem pg30Ff5 : presenteEn pg30F.n pg30F.nodos pg30F.falta pg30F.fallo := by decide +kernel
private theorem pg30Ff6 : buscar pg30M pg30G.b pg30G.mascara pg30F.idiomas pg30F.destinos pg30F.busqueda := by decide +kernel
private theorem pg30Ff7 : saltos pg30M pg30F.n pg30F.nodos pg30F.falta pg30F.idiomas pg30F.destinos := by decide +kernel
private theorem pg30Ff8 : bordes pg30M.n pg30F.n pg30G.t pg30F.nodos pg30F.pago pg30F.cola := by decide +kernel
private theorem pg30Ff9 : pg30F.publica := by decide +kernel
private theorem listapg30F : Lista pg30M pg30G pg30F :=
  ⟨pg30Ff0,pg30Ff1,pg30Ff2,pg30Ff3,pg30Ff4,pg30Ff5,pg30Ff6,pg30Ff7,pg30Ff8,pg30Ff9⟩

private noncomputable def pg30T : TablaProducto := tomaProducto% "datos/P8-30.prod"
private theorem pg30Tf0 : pg30M.w=28 := by decide +kernel
private theorem pg30Tf1 : acaba pg30M.n pg30T.t := by decide +kernel
private theorem pg30Tf2 : registro pg30M.m pg30T.inicio.cant pg30T.t pg30T.inicio.datos := by decide +kernel
private theorem pg30Tf3 : indica pg30M.m pg30T.lista pg30T.inicio.control := by decide +kernel
private theorem pg30Tf4 : carga pg30M.m pg30T.lista pg30T.t pg30T.v pg30T.completar := by decide +kernel
private theorem pg30Tf5 : buscar pg30M pg30T.b pg30T.mascara pg30T.t.a pg30T.d.x pg30T.da := by decide +kernel
private theorem pg30Tf6 : buscar pg30M pg30T.b pg30T.mascara pg30T.t.b pg30T.d.y pg30T.db := by decide +kernel
private theorem pg30Tf7 : enLetra pg30M pg30T.t pg30T.d 1 pg30T.uno := by decide +kernel
private theorem pg30Tf8 : enLetra pg30M pg30T.t pg30T.d 2 pg30T.dos := by decide +kernel
private theorem pg30Tf9 : enLetra pg30M pg30T.t pg30T.d 3 pg30T.tres := by decide +kernel
private theorem pg30Tf10 : porTres pg30M pg30T.t pg30T.v pg30T.d pg30T.separador := by decide +kernel
private theorem prodpg30T : Probada pg30M pg30T :=
  ⟨pg30Tf0,pg30Tf1,pg30Tf2,pg30Tf3,pg30Tf4,pg30Tf5,pg30Tf6,pg30Tf7,pg30Tf8,pg30Tf9,pg30Tf10⟩

private noncomputable def pg30Z : Pliego := tomaPliego% "datos/P8-30.esp"
private theorem pg30If0 : cumpleCero pg30M.n pg30Z.x pg30Z.valor := by decide +kernel
private theorem pg30If1 : buscar pg30M 30 pg30G.mascara pg30Z.x.pred pg30Z.x.bruto pg30Z.x.direcciones := by decide +kernel
private theorem pg30If2 : verificarArco pg30M pg30Z.x pg30Z.y pg30Z.valor 1 pg30Z.d.a := by decide +kernel
private theorem pg30If3 : verificarArco pg30M pg30Z.x pg30Z.y pg30Z.valor 2 pg30Z.d.b := by decide +kernel
private theorem pg30If4 : verificarArco pg30M pg30Z.x pg30Z.y pg30Z.valor 3 pg30Z.d.c := by decide +kernel
private theorem pg30I : Movimientos pg30M 30 pg30G.mascara pg30Z.x pg30Z.y pg30Z.valor pg30Z.d :=
  ⟨pg30If0,pg30If1,pg30If2,pg30If3,pg30If4⟩
private theorem pg30Df0 : cumpleCero pg30M.n pg30Z.y pg30Z.valor := by decide +kernel
private theorem pg30Df1 : buscar pg30M 30 pg30G.mascara pg30Z.y.pred pg30Z.y.bruto pg30Z.y.direcciones := by decide +kernel
private theorem pg30Df2 : verificarArco pg30M pg30Z.y pg30Z.x pg30Z.valor 1 pg30Z.e.a := by decide +kernel
private theorem pg30Df3 : verificarArco pg30M pg30Z.y pg30Z.x pg30Z.valor 2 pg30Z.e.b := by decide +kernel
private theorem pg30Df4 : verificarArco pg30M pg30Z.y pg30Z.x pg30Z.valor 3 pg30Z.e.c := by decide +kernel
private theorem pg30D : Movimientos pg30M 30 pg30G.mascara pg30Z.y pg30Z.x pg30Z.valor pg30Z.e :=
  ⟨pg30Df0,pg30Df1,pg30Df2,pg30Df3,pg30Df4⟩

private theorem pg30par : sincronas pg30Z.d pg30Z.e := by decide +kernel
private theorem pg30letras : muestraE pg30M pg30Z.x pg30Z.y pg30Z.lenguas := by decide +kernel

private noncomputable def pg30espejos := pg30Z.lenguas
private theorem pg30gira {A : Mundo} (h : Coinciden pg30M A 30) :
    pg30espejos.fiel A :=
  pliego_bien (p:=pg30Z) pg30I pg30D (by decide +kernel) (by decide +kernel)
    pg30par pg30letras h

private noncomputable def pg30Y0 : Coleccion Testigo := tomaTestigos% "datos/P8-30-0.ped"
private theorem okpg30Y0 : pg30Y0.todas
    (Testigo.ver columnas pg30F.carta pg30T.inicio pg30espejos) := by decide +kernel

private noncomputable def pg30Y1 : Coleccion Testigo := tomaTestigos% "datos/P8-30-1.ped"
private theorem okpg30Y1 : pg30Y1.todas
    (Testigo.ver columnas pg30F.carta pg30T.inicio pg30espejos) := by decide +kernel

noncomputable def pg30Banco : Banco := (Coleccion.rama (bancoP pg30Y0) (bancoP pg30Y1))

theorem pg30Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg30M A 30) :
    Acredita (Excepcion A columnas) pg30Banco := by
  have a := listapg30F.menu reglaspg30G (M:=A) h
  have u := prodpg30T.correcta (M:=A) h z
  exact (acreditar (aceptaP z a u (pg30gira h) okpg30Y0) (aceptaP z a u (pg30gira h) okpg30Y1))

#print axioms pg30Verificado

end Particion592.Nucleo.Caso8
