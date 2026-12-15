import LeerEspejoK
import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg14extra : Nat := tomaNumero% "datos/P7-14.extra"
noncomputable def pg14M : Mundo := presenta baseL 14 pg14extra

private noncomputable def pg14G : Grupo := tomaGrupo% "datos/P7-14.serie"
private theorem pg14Gf0 : pg14G.t.bien pg14M.n pg14M.w := by decide +kernel
private theorem pg14Gf1 : buscar pg14M pg14G.b pg14G.mascara pg14G.t.a pg14G.d.a pg14G.a := by decide +kernel
private theorem pg14Gf2 : buscar pg14M pg14G.b pg14G.mascara pg14G.t.b pg14G.d.b pg14G.l := by decide +kernel
private theorem pg14Gf3 : buscar pg14M pg14G.b pg14G.mascara pg14G.t.c pg14G.d.c pg14G.c := by decide +kernel
private theorem pg14Gf4 : enlaza pg14M pg14G.t pg14G.d 1 pg14G.u := by decide +kernel
private theorem pg14Gf5 : enlaza pg14M pg14G.t pg14G.d 2 pg14G.v := by decide +kernel
private theorem pg14Gf6 : enlaza pg14M pg14G.t pg14G.d 3 pg14G.w := by decide +kernel
private theorem reglaspg14G : Reglas pg14M pg14G :=
  ⟨pg14Gf0,pg14Gf1,pg14Gf2,pg14Gf3,pg14Gf4,pg14Gf5,pg14Gf6⟩

private noncomputable def pg14F : Placa := tomaPlaca% "datos/P7-14.placa"
private theorem pg14Ff0 : pg14F.normal := by decide +kernel
private theorem pg14Ff1 : sinLetras pg14F.n pg14F.nodos := by decide +kernel
private theorem pg14Ff2 : pg14F.giros := by decide +kernel
private theorem pg14Ff3 : seguidas pg14F.m pg14F.nodos pg14F.cola pg14F.reforzar := by decide +kernel
private theorem pg14Ff4 : presenteEn pg14F.n pg14F.nodos pg14F.pago pg14F.acierto := by decide +kernel
private theorem pg14Ff5 : presenteEn pg14F.n pg14F.nodos pg14F.falta pg14F.fallo := by decide +kernel
private theorem pg14Ff6 : buscar pg14M pg14G.b pg14G.mascara pg14F.idiomas pg14F.destinos pg14F.busqueda := by decide +kernel
private theorem pg14Ff7 : saltos pg14M pg14F.n pg14F.nodos pg14F.falta pg14F.idiomas pg14F.destinos := by decide +kernel
private theorem pg14Ff8 : bordes pg14M.n pg14F.n pg14G.t pg14F.nodos pg14F.pago pg14F.cola := by decide +kernel
private theorem pg14Ff9 : pg14F.publica := by decide +kernel
private theorem listapg14F : Lista pg14M pg14G pg14F :=
  ⟨pg14Ff0,pg14Ff1,pg14Ff2,pg14Ff3,pg14Ff4,pg14Ff5,pg14Ff6,pg14Ff7,pg14Ff8,pg14Ff9⟩

private noncomputable def pg14T : TablaProducto := tomaProducto% "datos/P7-14.prod"
private theorem pg14Tf0 : pg14M.w=28 := by decide +kernel
private theorem pg14Tf1 : acaba pg14M.n pg14T.t := by decide +kernel
private theorem pg14Tf2 : registro pg14M.m pg14T.inicio.cant pg14T.t pg14T.inicio.datos := by decide +kernel
private theorem pg14Tf3 : indica pg14M.m pg14T.lista pg14T.inicio.control := by decide +kernel
private theorem pg14Tf4 : carga pg14M.m pg14T.lista pg14T.t pg14T.v pg14T.completar := by decide +kernel
private theorem pg14Tf5 : buscar pg14M pg14T.b pg14T.mascara pg14T.t.a pg14T.d.x pg14T.da := by decide +kernel
private theorem pg14Tf6 : buscar pg14M pg14T.b pg14T.mascara pg14T.t.b pg14T.d.y pg14T.db := by decide +kernel
private theorem pg14Tf7 : enLetra pg14M pg14T.t pg14T.d 1 pg14T.uno := by decide +kernel
private theorem pg14Tf8 : enLetra pg14M pg14T.t pg14T.d 2 pg14T.dos := by decide +kernel
private theorem pg14Tf9 : enLetra pg14M pg14T.t pg14T.d 3 pg14T.tres := by decide +kernel
private theorem pg14Tf10 : porTres pg14M pg14T.t pg14T.v pg14T.d pg14T.separador := by decide +kernel
private theorem prodpg14T : Probada pg14M pg14T :=
  ⟨pg14Tf0,pg14Tf1,pg14Tf2,pg14Tf3,pg14Tf4,pg14Tf5,pg14Tf6,pg14Tf7,pg14Tf8,pg14Tf9,pg14Tf10⟩

private noncomputable def pg14Z : Pliego := tomaPliego% "datos/P7-14.esp"
private theorem pg14If0 : cumpleCero pg14M.n pg14Z.x pg14Z.valor := by decide +kernel
private theorem pg14If1 : buscar pg14M 14 pg14G.mascara pg14Z.x.pred pg14Z.x.bruto pg14Z.x.direcciones := by decide +kernel
private theorem pg14If2 : verificarArco pg14M pg14Z.x pg14Z.y pg14Z.valor 1 pg14Z.d.a := by decide +kernel
private theorem pg14If3 : verificarArco pg14M pg14Z.x pg14Z.y pg14Z.valor 2 pg14Z.d.b := by decide +kernel
private theorem pg14If4 : verificarArco pg14M pg14Z.x pg14Z.y pg14Z.valor 3 pg14Z.d.c := by decide +kernel
private theorem pg14I : Movimientos pg14M 14 pg14G.mascara pg14Z.x pg14Z.y pg14Z.valor pg14Z.d :=
  ⟨pg14If0,pg14If1,pg14If2,pg14If3,pg14If4⟩
private theorem pg14Df0 : cumpleCero pg14M.n pg14Z.y pg14Z.valor := by decide +kernel
private theorem pg14Df1 : buscar pg14M 14 pg14G.mascara pg14Z.y.pred pg14Z.y.bruto pg14Z.y.direcciones := by decide +kernel
private theorem pg14Df2 : verificarArco pg14M pg14Z.y pg14Z.x pg14Z.valor 1 pg14Z.e.a := by decide +kernel
private theorem pg14Df3 : verificarArco pg14M pg14Z.y pg14Z.x pg14Z.valor 2 pg14Z.e.b := by decide +kernel
private theorem pg14Df4 : verificarArco pg14M pg14Z.y pg14Z.x pg14Z.valor 3 pg14Z.e.c := by decide +kernel
private theorem pg14D : Movimientos pg14M 14 pg14G.mascara pg14Z.y pg14Z.x pg14Z.valor pg14Z.e :=
  ⟨pg14Df0,pg14Df1,pg14Df2,pg14Df3,pg14Df4⟩

private theorem pg14par : sincronas pg14Z.d pg14Z.e := by decide +kernel
private theorem pg14letras : muestraE pg14M pg14Z.x pg14Z.y pg14Z.lenguas := by decide +kernel

private noncomputable def pg14espejos := pg14Z.lenguas
private theorem pg14gira {A : Mundo} (h : Coinciden pg14M A 14) :
    pg14espejos.fiel A :=
  pliego_bien (p:=pg14Z) pg14I pg14D (by decide +kernel) (by decide +kernel)
    pg14par pg14letras h

private noncomputable def pg14Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-14-0.ped"
private theorem okpg14Y0 : pg14Y0.todas
    (Testigo.ver columnas pg14F.carta pg14T.inicio pg14espejos) := by decide +kernel

private noncomputable def pg14Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-14-1.ped"
private theorem okpg14Y1 : pg14Y1.todas
    (Testigo.ver columnas pg14F.carta pg14T.inicio pg14espejos) := by decide +kernel

private noncomputable def pg14Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-14-2.ped"
private theorem okpg14Y2 : pg14Y2.todas
    (Testigo.ver columnas pg14F.carta pg14T.inicio pg14espejos) := by decide +kernel

private noncomputable def pg14Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-14-3.ped"
private theorem okpg14Y3 : pg14Y3.todas
    (Testigo.ver columnas pg14F.carta pg14T.inicio pg14espejos) := by decide +kernel

private noncomputable def pg14Y4 : Coleccion Testigo := tomaTestigos% "datos/P7-14-4.ped"
private theorem okpg14Y4 : pg14Y4.todas
    (Testigo.ver columnas pg14F.carta pg14T.inicio pg14espejos) := by decide +kernel

private noncomputable def pg14Y5 : Coleccion Testigo := tomaTestigos% "datos/P7-14-5.ped"
private theorem okpg14Y5 : pg14Y5.todas
    (Testigo.ver columnas pg14F.carta pg14T.inicio pg14espejos) := by decide +kernel

private noncomputable def pg14Y6 : Coleccion Testigo := tomaTestigos% "datos/P7-14-6.ped"
private theorem okpg14Y6 : pg14Y6.todas
    (Testigo.ver columnas pg14F.carta pg14T.inicio pg14espejos) := by decide +kernel

noncomputable def pg14Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg14Y0) (Coleccion.rama (bancoP pg14Y1) (bancoP pg14Y2))) (Coleccion.rama (Coleccion.rama (bancoP pg14Y3) (bancoP pg14Y4)) (Coleccion.rama (bancoP pg14Y5) (bancoP pg14Y6))))

theorem pg14Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg14M A 14) :
    Acredita (Excepcion A columnas) pg14Banco := by
  have a := listapg14F.menu reglaspg14G (M:=A) h
  have u := prodpg14T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (pg14gira h) okpg14Y0) (acreditar (aceptaP z a u (pg14gira h) okpg14Y1) (aceptaP z a u (pg14gira h) okpg14Y2))) (acreditar (acreditar (aceptaP z a u (pg14gira h) okpg14Y3) (aceptaP z a u (pg14gira h) okpg14Y4)) (acreditar (aceptaP z a u (pg14gira h) okpg14Y5) (aceptaP z a u (pg14gira h) okpg14Y6))))

#print axioms pg14Verificado

end Particion592.Nucleo.Caso7
