import LeerEspejoK
import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg46extra : Nat := tomaNumero% "datos/P5-46.extra"
noncomputable def pg46M : Mundo := presenta baseL 46 pg46extra

private noncomputable def pg46G : Grupo := tomaGrupo% "datos/P5-46.serie"
private theorem pg46Gf0 : pg46G.t.bien pg46M.n pg46M.w := by decide +kernel
private theorem pg46Gf1 : buscar pg46M pg46G.b pg46G.mascara pg46G.t.a pg46G.d.a pg46G.a := by decide +kernel
private theorem pg46Gf2 : buscar pg46M pg46G.b pg46G.mascara pg46G.t.b pg46G.d.b pg46G.l := by decide +kernel
private theorem pg46Gf3 : buscar pg46M pg46G.b pg46G.mascara pg46G.t.c pg46G.d.c pg46G.c := by decide +kernel
private theorem pg46Gf4 : enlaza pg46M pg46G.t pg46G.d 1 pg46G.u := by decide +kernel
private theorem pg46Gf5 : enlaza pg46M pg46G.t pg46G.d 2 pg46G.v := by decide +kernel
private theorem pg46Gf6 : enlaza pg46M pg46G.t pg46G.d 3 pg46G.w := by decide +kernel
private theorem reglaspg46G : Reglas pg46M pg46G :=
  ⟨pg46Gf0,pg46Gf1,pg46Gf2,pg46Gf3,pg46Gf4,pg46Gf5,pg46Gf6⟩

private noncomputable def pg46F : Placa := tomaPlaca% "datos/P5-46.placa"
private theorem pg46Ff0 : pg46F.normal := by decide +kernel
private theorem pg46Ff1 : sinLetras pg46F.n pg46F.nodos := by decide +kernel
private theorem pg46Ff2 : pg46F.giros := by decide +kernel
private theorem pg46Ff3 : seguidas pg46F.m pg46F.nodos pg46F.cola pg46F.reforzar := by decide +kernel
private theorem pg46Ff4 : presenteEn pg46F.n pg46F.nodos pg46F.pago pg46F.acierto := by decide +kernel
private theorem pg46Ff5 : presenteEn pg46F.n pg46F.nodos pg46F.falta pg46F.fallo := by decide +kernel
private theorem pg46Ff6 : buscar pg46M pg46G.b pg46G.mascara pg46F.idiomas pg46F.destinos pg46F.busqueda := by decide +kernel
private theorem pg46Ff7 : saltos pg46M pg46F.n pg46F.nodos pg46F.falta pg46F.idiomas pg46F.destinos := by decide +kernel
private theorem pg46Ff8 : bordes pg46M.n pg46F.n pg46G.t pg46F.nodos pg46F.pago pg46F.cola := by decide +kernel
private theorem pg46Ff9 : pg46F.publica := by decide +kernel
private theorem listapg46F : Lista pg46M pg46G pg46F :=
  ⟨pg46Ff0,pg46Ff1,pg46Ff2,pg46Ff3,pg46Ff4,pg46Ff5,pg46Ff6,pg46Ff7,pg46Ff8,pg46Ff9⟩

private noncomputable def pg46T : TablaProducto := tomaProducto% "datos/P5-46.prod"
private theorem pg46Tf0 : pg46M.w=28 := by decide +kernel
private theorem pg46Tf1 : acaba pg46M.n pg46T.t := by decide +kernel
private theorem pg46Tf2 : registro pg46M.m pg46T.inicio.cant pg46T.t pg46T.inicio.datos := by decide +kernel
private theorem pg46Tf3 : indica pg46M.m pg46T.lista pg46T.inicio.control := by decide +kernel
private theorem pg46Tf4 : carga pg46M.m pg46T.lista pg46T.t pg46T.v pg46T.completar := by decide +kernel
private theorem pg46Tf5 : buscar pg46M pg46T.b pg46T.mascara pg46T.t.a pg46T.d.x pg46T.da := by decide +kernel
private theorem pg46Tf6 : buscar pg46M pg46T.b pg46T.mascara pg46T.t.b pg46T.d.y pg46T.db := by decide +kernel
private theorem pg46Tf7 : enLetra pg46M pg46T.t pg46T.d 1 pg46T.uno := by decide +kernel
private theorem pg46Tf8 : enLetra pg46M pg46T.t pg46T.d 2 pg46T.dos := by decide +kernel
private theorem pg46Tf9 : enLetra pg46M pg46T.t pg46T.d 3 pg46T.tres := by decide +kernel
private theorem pg46Tf10 : porTres pg46M pg46T.t pg46T.v pg46T.d pg46T.separador := by decide +kernel
private theorem prodpg46T : Probada pg46M pg46T :=
  ⟨pg46Tf0,pg46Tf1,pg46Tf2,pg46Tf3,pg46Tf4,pg46Tf5,pg46Tf6,pg46Tf7,pg46Tf8,pg46Tf9,pg46Tf10⟩

private noncomputable def pg46Z : Pliego := tomaPliego% "datos/P5-46.esp"
private theorem pg46If0 : cumpleCero pg46M.n pg46Z.x pg46Z.valor := by decide +kernel
private theorem pg46If1 : buscar pg46M 46 pg46G.mascara pg46Z.x.pred pg46Z.x.bruto pg46Z.x.direcciones := by decide +kernel
private theorem pg46If2 : verificarArco pg46M pg46Z.x pg46Z.y pg46Z.valor 1 pg46Z.d.a := by decide +kernel
private theorem pg46If3 : verificarArco pg46M pg46Z.x pg46Z.y pg46Z.valor 2 pg46Z.d.b := by decide +kernel
private theorem pg46If4 : verificarArco pg46M pg46Z.x pg46Z.y pg46Z.valor 3 pg46Z.d.c := by decide +kernel
private theorem pg46I : Movimientos pg46M 46 pg46G.mascara pg46Z.x pg46Z.y pg46Z.valor pg46Z.d :=
  ⟨pg46If0,pg46If1,pg46If2,pg46If3,pg46If4⟩
private theorem pg46Df0 : cumpleCero pg46M.n pg46Z.y pg46Z.valor := by decide +kernel
private theorem pg46Df1 : buscar pg46M 46 pg46G.mascara pg46Z.y.pred pg46Z.y.bruto pg46Z.y.direcciones := by decide +kernel
private theorem pg46Df2 : verificarArco pg46M pg46Z.y pg46Z.x pg46Z.valor 1 pg46Z.e.a := by decide +kernel
private theorem pg46Df3 : verificarArco pg46M pg46Z.y pg46Z.x pg46Z.valor 2 pg46Z.e.b := by decide +kernel
private theorem pg46Df4 : verificarArco pg46M pg46Z.y pg46Z.x pg46Z.valor 3 pg46Z.e.c := by decide +kernel
private theorem pg46D : Movimientos pg46M 46 pg46G.mascara pg46Z.y pg46Z.x pg46Z.valor pg46Z.e :=
  ⟨pg46Df0,pg46Df1,pg46Df2,pg46Df3,pg46Df4⟩

private theorem pg46par : sincronas pg46Z.d pg46Z.e := by decide +kernel
private theorem pg46letras : muestraE pg46M pg46Z.x pg46Z.y pg46Z.lenguas := by decide +kernel

private noncomputable def pg46espejos := pg46Z.lenguas
private theorem pg46gira {A : Mundo} (h : Coinciden pg46M A 46) :
    pg46espejos.fiel A :=
  pliego_bien (p:=pg46Z) pg46I pg46D (by decide +kernel) (by decide +kernel)
    pg46par pg46letras h

private noncomputable def pg46Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-46-0.ped"
private theorem okpg46Y0 : pg46Y0.todas
    (Testigo.ver columnas pg46F.carta pg46T.inicio pg46espejos) := by decide +kernel

private noncomputable def pg46Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-46-1.ped"
private theorem okpg46Y1 : pg46Y1.todas
    (Testigo.ver columnas pg46F.carta pg46T.inicio pg46espejos) := by decide +kernel

noncomputable def pg46Banco : Banco := (Coleccion.rama (bancoP pg46Y0) (bancoP pg46Y1))

theorem pg46Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg46M A 46) :
    Acredita (Excepcion A columnas) pg46Banco := by
  have a := listapg46F.menu reglaspg46G (M:=A) h
  have u := prodpg46T.correcta (M:=A) h z
  exact (acreditar (aceptaP z a u (pg46gira h) okpg46Y0) (aceptaP z a u (pg46gira h) okpg46Y1))

#print axioms pg46Verificado

end Particion592.Nucleo.Caso5
