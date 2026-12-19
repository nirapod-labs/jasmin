A call may write a sub-array or an array cell. The safety model receives these
results in auxiliary variables and copies them after the call.

  $ ../../jasmin2ec -m safety subarray.jazz -o Subarray.ec
  $ awk '/<@ fill/,/return/' Subarray.ec
      (aux, aux_0, aux_init, tmp__trace) <@ fill ((SBArray32_16.get_sub64 p 2),
      x, (SBArray32_16.get_sub p_init (8 * 2)));
      trace_main <- (trace_main ++ tmp__trace);
      aux_init_0 <- true;
      trace_main <-
      (trace_main ++ [(Assert, ((0 <= (2 * 8)) /\ (((2 * 8) + 16) <= 32)))]);
      p <- (SBArray32_16.set_sub64 p 2 aux);
      p_init <- (SBArray32_16.set_sub p_init (8 * 2) aux_init);
      trace_main <- (trace_main ++ [(Assert, true)]);
      trace_main <-
      (trace_main ++ [(Assert, ((0 <= (0 * 8)) /\ (((0 * 8) + 8) <= 32)))]);
      trace_main <- (trace_main ++ [(Assert, aux_init_0)]);
      p <- (BArray32.set64 p 0 aux_0);
      p_init <- (BArray32.set64 p_init 0 (W64.of_int 18446744073709551615));
      return (p, p_init, trace_main);
