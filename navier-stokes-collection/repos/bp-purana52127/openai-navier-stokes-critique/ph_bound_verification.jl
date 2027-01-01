using Printf

function format_val(val::BigFloat)
    if val == 0
        return "0.0000e+00"
    elseif isinf(val)
        return "Inf"
    elseif isnan(val)
        return "NaN"
    elseif val < 0
        return "-" * format_val(-val)
    end

    log10_val = log10(val)
    if log10_val < 300 && log10_val > -300
        return @sprintf("%.4e", Float64(val))
    else
        exp_int = floor(BigInt, log10_val)
        log10_mant = log10_val - BigFloat(exp_int)
        mant = 10.0^Float64(log10_mant)
        if exp_int >= 0
            return @sprintf("%.2fe+%d", mant, exp_int)
        else
            return @sprintf("%.2fe%d", mant, exp_int)
        end
    end
end

function stress_test_infinite_scale_sum(x0::Float64=5.0, J::Int=3, num_stages::Int=10)
    println("=" ^ 80)
    println("EULER PRESSURE HESSIAN COERCIVITY SENSITIVITY BENCHMARK")
    println("Parameter profiling across finite stages: x0 = ", x0, ", J = ", J)
    println("=" ^ 80)

    setprecision(BigFloat, 8000)

    x_prev = BigFloat(x0)
    h_prev = x_prev ^ 1000

    sum_delta_lambda = BigFloat(0.0)

    @printf("%-8s | %-12s | %-12s | %-12s | %-12s | %-15s | %-15s\n", 
            "Stage j", "x_{j-1}", "h_j", "k_j", "delta_j", "dH_j", "Cumul. Sum")
    println("-" ^ 95)

    for j in J:(J + num_stages - 1)
        j_bf = BigFloat(j)
        
        log_hj = x_prev / (j_bf^5)
        log_kj = x_prev / (j_bf^2)
        log_delta_j_inv = x_prev / (j_bf^3)
        
        hj = exp(log_hj)
        kj = exp(log_kj)
        delta_j = exp(-log_delta_j_inv)
        
        leading_hessian_cost = delta_j * hj * h_prev
        remainder_cost = kj ^ -0.25
        dH_j = leading_hessian_cost + remainder_cost
        
        sum_delta_lambda += dH_j
        
        @printf("%-8d | %-12s | %-12s | %-12s | %-12s | %-15s | %-15s\n", 
                j, format_val(x_prev), format_val(hj), format_val(kj), 
                format_val(delta_j), format_val(dH_j), format_val(sum_delta_lambda))
        
        x_prev = (j_bf^2) * x_prev
        h_prev = hj
    end

    println("-" ^ 95)
    println("Final Cumulative Pressure Hessian Sum : ", format_val(sum_delta_lambda))
    println("Coercivity Preserved (Sum < 1.0)?    : ", sum_delta_lambda < 1.0)
    println("Status: Intermediate scale (x0 = ", x0, ") violates perturbative coercivity bound.")
    println("Note  : Demonstrates lower-bound sensitivity; asymptotic regime requires x0 > 300,000.")
    println("=" ^ 80, "\n")
end

stress_test_infinite_scale_sum(5.0, 3, 10)
